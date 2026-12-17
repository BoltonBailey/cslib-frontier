/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Lex
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.TypeStar

/-!
# Bender–Knuth Involution, All-CommRing Pieri Rules, Kostka Numbers, and the Integral Schur Basis

Develops the strictly zero-`Real` and zero-`Complex` combinatorial module theory of Schur
polynomials over arbitrary commutative rings (including `ℤ`, `ZMod 1`, `ZMod 2`, and `ZMod 4`)
directly on the unified `YoungTableaux.Basic` / `YoungTableaux.Schensted` stack and Mathlib's
`YoungDiagram`, `SemistandardYoungTableau`, `Nat.Partition`, `MvPolynomial.hsymm`,
`MvPolynomial.esymm`, and `MvPolynomial.symmetricSubalgebra`:

* **Bender–Knuth (1972) involution (`benderKnuthSwap`):** computable adjacent-letter involution
  on `SemistandardYoungTableau lam` preserving non-`{r, r + 1}` and vertically paired entries
  while swapping the multiplicities of `r` and `r + 1`, yielding `S_m`-symmetry
  (`isSymmetric_schurPoly`) of `YoungTableaux.schurPoly`.
* **All-`CommRing` horizontal and vertical Pieri (1893) rules (`pieri_horizontal_schur`,
  `pieri_vertical_schur`):** unified `horiz : Bool` bijective Schensted row-bumping proofs of
  `s_λ * h_d = ∑_{μ/λ horiz d-strip} s_μ` and `s_λ * e_d = ∑_{μ/λ vert d-strip} s_μ` against
  Mathlib's `MvPolynomial.hsymm` and `MvPolynomial.esymm`.
* **Kostka (1882) dominance unitriangularity and free `R`-module Schur basis (`kostkaNum`,
  `kostkaNum_self`, `dominatedBy_of_kostkaNum_ne_zero`, `schurBasisSymmetricSubalgebra`):**
  computable Kostka numbers `K_{λ, μ}`, unitriangularity `K_{λ, λ} = 1` and `K_{λ, μ} ≠ 0 → μ ⊴ λ`,
  and the free `R`-module basis `{s_λ : ℓ(λ) ≤ m}` of `MvPolynomial.symmetricSubalgebra (Fin m) R`.

Complements `CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon`
(Cauchy bialternant, Jacobi–Trudi, and Weyl dimension formulas) and
`CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK` (Robinson–Schensted–Knuth and Cauchy
identities), all sharing the single canonical `YoungTableaux.schurPoly`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

open scoped BigOperators
open YoungTableaux

universe u

/-! ### Private Bender–Knuth involution on `FinSSYT` -/

section BenderKnuthPrivate

private def bkIsPaired {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  if T c = a then
    if hdown : (c.val.fst + 1, c.val.snd) ∈ lam.cells then
      decide (T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ = b)
    else false
  else if T c = b then
    if 0 < c.val.fst then
      if hup : (c.val.fst - 1, c.val.snd) ∈ lam.cells then
        decide (T ⟨(c.val.fst - 1, c.val.snd), hup⟩ = a)
      else false
    else false
  else false

private theorem bkIsPaired_a_iff {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hTa : T c = ⟨r, Nat.lt_of_succ_lt hr⟩) :
    bkIsPaired r hr T c = true ↔
      ∃ hd : (c.val.fst + 1, c.val.snd) ∈ lam.cells,
        T ⟨(c.val.fst + 1, c.val.snd), hd⟩ = ⟨r + 1, hr⟩ := by
  unfold bkIsPaired
  simp only [hTa, ↓reduceIte]
  split_ifs with hd
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hd, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hd⟩

private theorem bkIsPaired_b_iff {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hTb : T c = ⟨r + 1, hr⟩) :
    bkIsPaired r hr T c = true ↔
      0 < c.val.fst ∧ ∃ hu : (c.val.fst - 1, c.val.snd) ∈ lam.cells,
        T ⟨(c.val.fst - 1, c.val.snd), hu⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  have hne : (⟨r + 1, hr⟩ : Fin m) ≠ ⟨r, Nat.lt_of_succ_lt hr⟩ := by
    intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
  unfold bkIsPaired
  simp only [hTb, hne, ↓reduceIte]
  split_ifs with hpos hu
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hpos, hu, h⟩, fun ⟨_, _, h⟩ => h⟩
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => absurd h hu⟩
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hpos⟩

private theorem bkIsPaired_eq_false_of_ne {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (h1 : T c ≠ ⟨r, Nat.lt_of_succ_lt hr⟩) (h2 : T c ≠ ⟨r + 1, hr⟩) :
    bkIsPaired r hr T c = false := by
  unfold bkIsPaired
  simp only [h1, h2, ↓reduceIte]

private def bkIsFreeA {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  decide (T c = ⟨r, Nat.lt_of_succ_lt hr⟩) && !bkIsPaired r hr T c

private def bkIsFreeB {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  decide (T c = ⟨r + 1, hr⟩) && !bkIsPaired r hr T c

private def bkRowFreeACols {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  (Finset.range (lam.rowLen i)).filter fun j =>
    if h : (i, j) ∈ lam.cells then bkIsFreeA r hr T ⟨(i, j), h⟩ else false

private def bkRowFreeBCols {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  (Finset.range (lam.rowLen i)).filter fun j =>
    if h : (i, j) ∈ lam.cells then bkIsFreeB r hr T ⟨(i, j), h⟩ else false

private def bkRowFreeCols {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  bkRowFreeACols r hr T i ∪ bkRowFreeBCols r hr T i

private def bkSwapFn {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Fin m :=
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  let i := c.val.fst
  let j := c.val.snd
  let freeA := bkRowFreeACols r hr T i
  let freeB := bkRowFreeBCols r hr T i
  let freeAll := freeA ∪ freeB
  if hj : j ∈ freeAll then
    let lo := freeAll.min' ⟨j, hj⟩
    if j < lo + freeB.card then a else b
  else T c

private theorem bk_mem_freeACols_iff {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i j : ℕ) :
    j ∈ bkRowFreeACols r hr T i ↔
      ∃ h : (i, j) ∈ lam.cells,
        T ⟨(i, j), h⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ ∧
          bkIsPaired r hr T ⟨(i, j), h⟩ = false := by
  simp only [bkRowFreeACols, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hpred⟩
    have hcell : (i, j) ∈ lam.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hj
    simp only [hcell, ↓reduceDIte, bkIsFreeA, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hpred
    exact ⟨hcell, hpred.1, hpred.2⟩
  · rintro ⟨hcell, hTa, hnp⟩
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mp hcell, ?_⟩
    simp only [hcell, ↓reduceDIte, bkIsFreeA, hTa, hnp, decide_true, Bool.not_false, Bool.and_self]

private theorem bk_mem_freeBCols_iff {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i j : ℕ) :
    j ∈ bkRowFreeBCols r hr T i ↔
      ∃ h : (i, j) ∈ lam.cells,
        T ⟨(i, j), h⟩ = ⟨r + 1, hr⟩ ∧
          bkIsPaired r hr T ⟨(i, j), h⟩ = false := by
  simp only [bkRowFreeBCols, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hpred⟩
    have hcell : (i, j) ∈ lam.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hj
    simp only [hcell, ↓reduceDIte, bkIsFreeB, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hpred
    exact ⟨hcell, hpred.1, hpred.2⟩
  · rintro ⟨hcell, hTb, hnp⟩
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mp hcell, ?_⟩
    simp only [hcell, ↓reduceDIte, bkIsFreeB, hTb, hnp, decide_true, Bool.not_false, Bool.and_self]

private theorem bk_freeA_lt_freeB {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) (i j₁ j₂ : ℕ)
    (h1 : j₁ ∈ bkRowFreeACols r hr T i) (h2 : j₂ ∈ bkRowFreeBCols r hr T i) :
    j₁ < j₂ := by
  obtain ⟨hc1, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j₁).mp h1
  obtain ⟨hc2, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j₂).mp h2
  by_contra hge
  have hle : (T ⟨(i, j₂), hc2⟩).val ≤ (T ⟨(i, j₁), hc1⟩).val :=
    hT.1 ⟨(i, j₂), hc2⟩ ⟨(i, j₁), hc1⟩ rfl (by dsimp only; omega)
  rw [hTa, hTb] at hle
  dsimp only at hle
  omega

private theorem bk_freeA_disjoint_freeB {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) :
    Disjoint (bkRowFreeACols r hr T i) (bkRowFreeBCols r hr T i) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  obtain ⟨_, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j).mp h1
  obtain ⟨_, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j).mp h2
  have hval : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m).val = (⟨r + 1, hr⟩ : Fin m).val :=
    congrArg Fin.val (hTa.symm.trans hTb)
  dsimp only at hval
  omega

private theorem bk_free_cell_info {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) :
    c.val.snd ∈ bkRowFreeCols r hr T c.val.fst ↔
      (T c = ⟨r, Nat.lt_of_succ_lt hr⟩ ∨ T c = ⟨r + 1, hr⟩) ∧
        bkIsPaired r hr T c = false := by
  have hcEq : (⟨(c.val.fst, c.val.snd), c.prop⟩ : YoungBox lam) = c :=
    Subtype.ext (Prod.eta c.val)
  simp only [bkRowFreeCols, Finset.mem_union, bk_mem_freeACols_iff, bk_mem_freeBCols_iff]
  constructor
  · rintro (⟨_, hTa, hnp⟩ | ⟨_, hTb, hnp⟩)
    · rw [hcEq] at hTa hnp; exact ⟨Or.inl hTa, hnp⟩
    · rw [hcEq] at hTb hnp; exact ⟨Or.inr hTb, hnp⟩
  · rintro ⟨hTa | hTb, hnp⟩
    · left; exact ⟨c.prop, hcEq.symm ▸ hTa, hcEq.symm ▸ hnp⟩
    · right; exact ⟨c.prop, hcEq.symm ▸ hTb, hcEq.symm ▸ hnp⟩

private theorem bk_paired_left_of_le {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) {c₁ c₂ : YoungBox lam}
    (hrow : c₁.val.fst = c₂.val.fst) (hcol : c₁.val.snd ≤ c₂.val.snd)
    (hT1 : T c₁ = ⟨r, Nat.lt_of_succ_lt hr⟩) (hT2 : T c₂ = ⟨r, Nat.lt_of_succ_lt hr⟩)
    (hp2 : bkIsPaired r hr T c₂ = true) :
    bkIsPaired r hr T c₁ = true := by
  obtain ⟨hdown2, hdownB⟩ := (bkIsPaired_a_iff r hr T c₂ hT2).mp hp2
  have hdown1 : (c₁.val.fst + 1, c₁.val.snd) ∈ lam.cells :=
    lam.up_left_mem (by omega) hcol hdown2
  have hgt : (T c₁).val < (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val :=
    hT.2 c₁ ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ (Nat.lt_succ_self _) rfl
  have hle' : (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val ≤
      (T ⟨(c₂.val.fst + 1, c₂.val.snd), hdown2⟩).val :=
    hT.1 ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ ⟨(c₂.val.fst + 1, c₂.val.snd), hdown2⟩
      (congrArg (· + 1) hrow) hcol
  rw [hT1] at hgt
  rw [hdownB] at hle'
  dsimp only at hgt hle'
  exact (bkIsPaired_a_iff r hr T c₁ hT1).mpr
    ⟨hdown1, Fin.ext (show (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val = r + 1 by omega)⟩

private theorem bk_paired_right_of_le {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) {c₁ c₂ : YoungBox lam}
    (hrow : c₁.val.fst = c₂.val.fst) (hcol : c₁.val.snd ≤ c₂.val.snd)
    (hT1 : T c₁ = ⟨r + 1, hr⟩) (hT2 : T c₂ = ⟨r + 1, hr⟩)
    (hp1 : bkIsPaired r hr T c₁ = true) :
    bkIsPaired r hr T c₂ = true := by
  obtain ⟨hpos1, hup1, hupA⟩ := (bkIsPaired_b_iff r hr T c₁ hT1).mp hp1
  have hup2 : (c₂.val.fst - 1, c₂.val.snd) ∈ lam.cells :=
    lam.up_left_mem (Nat.sub_le _ _) le_rfl c₂.prop
  have hle' : (T ⟨(c₁.val.fst - 1, c₁.val.snd), hup1⟩).val ≤
      (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val :=
    hT.1 ⟨(c₁.val.fst - 1, c₁.val.snd), hup1⟩ ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩
      (congrArg (· - 1) hrow) hcol
  have hlt' : (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val < (T c₂).val :=
    hT.2 ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ c₂
      (Nat.sub_lt (hrow ▸ hpos1) Nat.zero_lt_one) rfl
  rw [hupA] at hle'
  rw [hT2] at hlt'
  dsimp only at hle' hlt'
  exact (bkIsPaired_b_iff r hr T c₂ hT2).mpr
    ⟨hrow ▸ hpos1, hup2,
      Fin.ext (show (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val = r by omega)⟩

private theorem bk_freeCols_interval {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) (i j₁ j₂ j : ℕ)
    (h1 : j₁ ∈ bkRowFreeCols r hr T i) (h2 : j₂ ∈ bkRowFreeCols r hr T i)
    (hj1 : j₁ ≤ j) (hj2 : j ≤ j₂) :
    j ∈ bkRowFreeCols r hr T i := by
  have hc1_mem : (i, j₁) ∈ lam.cells := (Finset.mem_union.mp h1).elim
    (fun h => ((bk_mem_freeACols_iff r hr T i j₁).mp h).1)
    (fun h => ((bk_mem_freeBCols_iff r hr T i j₁).mp h).1)
  have hc2_mem : (i, j₂) ∈ lam.cells := (Finset.mem_union.mp h2).elim
    (fun h => ((bk_mem_freeACols_iff r hr T i j₂).mp h).1)
    (fun h => ((bk_mem_freeBCols_iff r hr T i j₂).mp h).1)
  have hcj : (i, j) ∈ lam.cells := lam.up_left_mem le_rfl hj2 hc2_mem
  have hinfo1 := (bk_free_cell_info r hr T ⟨(i, j₁), hc1_mem⟩).mp h1
  have hinfo2 := (bk_free_cell_info r hr T ⟨(i, j₂), hc2_mem⟩).mp h2
  have hle1 : (T ⟨(i, j₁), hc1_mem⟩).val ≤ (T ⟨(i, j), hcj⟩).val :=
    hT.1 ⟨(i, j₁), hc1_mem⟩ ⟨(i, j), hcj⟩ rfl hj1
  have hle2 : (T ⟨(i, j), hcj⟩).val ≤ (T ⟨(i, j₂), hc2_mem⟩).val :=
    hT.1 ⟨(i, j), hcj⟩ ⟨(i, j₂), hc2_mem⟩ rfl hj2
  have hge : r ≤ (T ⟨(i, j), hcj⟩).val := by
    rcases hinfo1.1 with h | h <;> rw [h] at hle1 <;> dsimp only at hle1 <;> omega
  have hle : (T ⟨(i, j), hcj⟩).val ≤ r + 1 := by
    rcases hinfo2.1 with h | h <;> rw [h] at hle2 <;> dsimp only at hle2 <;> omega
  refine (bk_free_cell_info r hr T ⟨(i, j), hcj⟩).mpr ?_
  rcases Nat.eq_or_lt_of_le hge with hEqA | hgtA
  · have hTa : T ⟨(i, j), hcj⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext hEqA.symm
    refine ⟨Or.inl hTa, Bool.eq_false_iff.mpr fun hp => ?_⟩
    have hTa1 : T ⟨(i, j₁), hc1_mem⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := by
      rcases hinfo1.1 with h | h
      · exact h
      · rw [h, hTa] at hle1
        exact absurd hle1 (by dsimp only; omega)
    exact Bool.noConfusion
      (hinfo1.2.symm.trans
        (bk_paired_left_of_le r hr hT (c₁ := ⟨(i, j₁), hc1_mem⟩) (c₂ := ⟨(i, j), hcj⟩)
          rfl hj1 hTa1 hTa hp))
  · have hTb : T ⟨(i, j), hcj⟩ = ⟨r + 1, hr⟩ :=
      Fin.ext (show (T ⟨(i, j), hcj⟩).val = r + 1 by omega)
    refine ⟨Or.inr hTb, Bool.eq_false_iff.mpr fun hp => ?_⟩
    have hTb2 : T ⟨(i, j₂), hc2_mem⟩ = ⟨r + 1, hr⟩ := by
      rcases hinfo2.1 with h | h
      · rw [h, hTb] at hle2
        exact absurd hle2 (by dsimp only; omega)
      · exact h
    exact Bool.noConfusion
      (hinfo2.2.symm.trans
        (bk_paired_right_of_le r hr hT (c₁ := ⟨(i, j), hcj⟩) (c₂ := ⟨(i, j₂), hc2_mem⟩)
          rfl hj2 hTb hTb2 hp))

private theorem bk_freeCols_eq_Ico {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) (i : ℕ)
    (hne : (bkRowFreeCols r hr T i).Nonempty) :
    let lo := (bkRowFreeCols r hr T i).min' hne
    ∀ j : ℕ, j ∈ bkRowFreeCols r hr T i ↔
      lo ≤ j ∧ j < lo + (bkRowFreeCols r hr T i).card := by
  intro lo
  let S := bkRowFreeCols r hr T i
  let hi := S.max' hne
  have hsub : S ⊆ Finset.Icc lo hi := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
  have hsup : Finset.Icc lo hi ⊆ S := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact bk_freeCols_interval r hr hT i lo hi j (Finset.min'_mem S hne) (Finset.max'_mem S hne)
      h1 h2
  have hEq : S = Finset.Icc lo hi := Finset.Subset.antisymm hsub hsup
  have hlo_le : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hne)
  intro j
  change j ∈ S ↔ lo ≤ j ∧ j < lo + S.card
  rw [hEq, Finset.mem_Icc, Nat.card_Icc]
  omega

private theorem bk_free_up_lt {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T)
    {i j : ℕ} (hj : j ∈ bkRowFreeCols r hr T i)
    (hpos : 0 < i) (hup : (i - 1, j) ∈ lam.cells) :
    (T ⟨(i - 1, j), hup⟩).val < r := by
  rcases Finset.mem_union.mp hj with ha | hb
  · obtain ⟨hc, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j).mp ha
    have hlt : (T ⟨(i - 1, j), hup⟩).val < (T ⟨(i, j), hc⟩).val :=
      hT.2 ⟨(i - 1, j), hup⟩ ⟨(i, j), hc⟩ (by dsimp only; omega) rfl
    rw [hTa] at hlt; exact hlt
  · obtain ⟨hc, hTb, hnp⟩ := (bk_mem_freeBCols_iff r hr T i j).mp hb
    have hlt : (T ⟨(i - 1, j), hup⟩).val < (T ⟨(i, j), hc⟩).val :=
      hT.2 ⟨(i - 1, j), hup⟩ ⟨(i, j), hc⟩ (by dsimp only; omega) rfl
    rw [hTb] at hlt; dsimp only at hlt
    by_contra hge
    have hEq : T ⟨(i - 1, j), hup⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by dsimp only; omega)
    have hp : bkIsPaired r hr T ⟨(i, j), hc⟩ = true :=
      (bkIsPaired_b_iff r hr T ⟨(i, j), hc⟩ hTb).mpr ⟨hpos, hup, hEq⟩
    rw [hnp] at hp
    exact Bool.noConfusion hp

private theorem bk_free_down_gt {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T)
    {i j : ℕ} (hj : j ∈ bkRowFreeCols r hr T i)
    (hdown : (i + 1, j) ∈ lam.cells) :
    r + 1 < (T ⟨(i + 1, j), hdown⟩).val := by
  rcases Finset.mem_union.mp hj with ha | hb
  · obtain ⟨hc, hTa, hnp⟩ := (bk_mem_freeACols_iff r hr T i j).mp ha
    have hlt : (T ⟨(i, j), hc⟩).val < (T ⟨(i + 1, j), hdown⟩).val :=
      hT.2 ⟨(i, j), hc⟩ ⟨(i + 1, j), hdown⟩ (by dsimp only; omega) rfl
    rw [hTa] at hlt; dsimp only at hlt
    by_contra hle
    have hEq : T ⟨(i + 1, j), hdown⟩ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
    have hp : bkIsPaired r hr T ⟨(i, j), hc⟩ = true :=
      (bkIsPaired_a_iff r hr T ⟨(i, j), hc⟩ hTa).mpr ⟨hdown, hEq⟩
    rw [hnp] at hp
    exact Bool.noConfusion hp
  · obtain ⟨hc, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j).mp hb
    have hlt : (T ⟨(i, j), hc⟩).val < (T ⟨(i + 1, j), hdown⟩).val :=
      hT.2 ⟨(i, j), hc⟩ ⟨(i + 1, j), hdown⟩ (by dsimp only; omega) rfl
    rw [hTb] at hlt; exact hlt

private theorem bkSwapFn_val_of_not_free {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hnot : c.val.snd ∉ bkRowFreeCols r hr T c.val.fst) :
    bkSwapFn r hr T c = T c := by
  unfold bkSwapFn
  simp only [bkRowFreeCols] at hnot
  simp only [hnot, ↓reduceDIte]

private theorem bkSwapFn_mem_ab_of_free {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hfree : c.val.snd ∈ bkRowFreeCols r hr T c.val.fst) :
    bkSwapFn r hr T c = ⟨r, Nat.lt_of_succ_lt hr⟩ ∨ bkSwapFn r hr T c = ⟨r + 1, hr⟩ := by
  unfold bkSwapFn
  simp only [bkRowFreeCols] at hfree
  simp only [hfree, ↓reduceDIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bk_not_free_of_ne {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hr1 : (T c).val ≠ r) (hr2 : (T c).val ≠ r + 1) :
    c.val.snd ∉ bkRowFreeCols r hr T c.val.fst := fun hf => by
  rcases ((bk_free_cell_info r hr T c).mp hf).1 with h | h
  · exact hr1 (congrArg Fin.val h)
  · exact hr2 (congrArg Fin.val h)

private theorem bkSwapFn_mem_ab_bounds {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hfree : c.val.snd ∈ bkRowFreeCols r hr T c.val.fst) :
    r ≤ (bkSwapFn r hr T c).val ∧ (bkSwapFn r hr T c).val ≤ r + 1 := by
  rcases bkSwapFn_mem_ab_of_free r hr T c hfree with h | h <;> (rw [h]; dsimp only; omega)

private theorem bkSwapFn_isFinSSYT {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) :
    IsFinSSYT (bkSwapFn r hr T) := by
  have hab_le : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) ≤ ⟨r + 1, hr⟩ := Nat.le_succ r
  constructor
  · intro c₁ c₂ hrow hcol
    by_cases h1 : c₁.val.snd ∈ bkRowFreeCols r hr T c₁.val.fst <;>
      by_cases h2 : c₂.val.snd ∈ bkRowFreeCols r hr T c₂.val.fst
    · unfold bkSwapFn
      have h1' : c₁.val.snd ∈ bkRowFreeACols r hr T c₁.val.fst ∪ bkRowFreeBCols r hr T c₁.val.fst :=
        h1
      have h2' : c₂.val.snd ∈ bkRowFreeACols r hr T c₂.val.fst ∪ bkRowFreeBCols r hr T c₂.val.fst :=
        h2
      simp only [h1', h2', ↓reduceDIte]
      have hmin_eq :
          (bkRowFreeACols r hr T c₂.val.fst ∪
            bkRowFreeBCols r hr T c₂.val.fst).min' ⟨c₂.val.snd, h2'⟩ =
          (bkRowFreeACols r hr T c₁.val.fst ∪
            bkRowFreeBCols r hr T c₁.val.fst).min' ⟨c₁.val.snd, h1'⟩ := by
        congr 1
        rw [hrow]
      have hcard_eq : (bkRowFreeBCols r hr T c₂.val.fst).card =
          (bkRowFreeBCols r hr T c₁.val.fst).card := by rw [hrow]
      rw [hmin_eq, hcard_eq]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact hab_le
      · omega
      · exact le_rfl
    · rw [bkSwapFn_val_of_not_free r hr T c₂ h2]
      have hinfo1 := (bk_free_cell_info r hr T c₁).mp h1
      have hle12 : (T c₁).val ≤ (T c₂).val := hT.1 c₁ c₂ hrow hcol
      have hT1_ge : r ≤ (T c₁).val :=
        hinfo1.1.elim (fun h => by rw [h]) (fun h => by rw [h]; exact Nat.le_succ r)
      have hT2_ge : r + 1 ≤ (T c₂).val := by
        by_contra hlt2
        have hT2_eqA : T c₂ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (show (T c₂).val = r by omega)
        have hT1_eqA : T c₁ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (show (T c₁).val = r by omega)
        have hp2 : bkIsPaired r hr T c₂ = true := by
          by_contra hnp2
          exact h2 ((bk_free_cell_info r hr T c₂).mpr ⟨Or.inl hT2_eqA, Bool.eq_false_iff.mpr hnp2⟩)
        exact Bool.noConfusion
          (hinfo1.2.symm.trans (bk_paired_left_of_le r hr hT hrow hcol hT1_eqA hT2_eqA hp2))
      have hbd := (bkSwapFn_mem_ab_bounds r hr T c₁ h1).2
      change (bkSwapFn r hr T c₁).val ≤ (T c₂).val
      omega
    · rw [bkSwapFn_val_of_not_free r hr T c₁ h1]
      have hinfo2 := (bk_free_cell_info r hr T c₂).mp h2
      have hle12 : (T c₁).val ≤ (T c₂).val := hT.1 c₁ c₂ hrow hcol
      have hT2_le : (T c₂).val ≤ r + 1 :=
        hinfo2.1.elim (fun h => by rw [h]; exact Nat.le_succ r) (fun h => by rw [h])
      have hT1_le : (T c₁).val ≤ r := by
        by_contra hgt1
        have hT1_eqB : T c₁ = ⟨r + 1, hr⟩ := Fin.ext (show (T c₁).val = r + 1 by omega)
        have hT2_eqB : T c₂ = ⟨r + 1, hr⟩ := Fin.ext (show (T c₂).val = r + 1 by omega)
        have hp1 : bkIsPaired r hr T c₁ = true := by
          by_contra hnp1
          exact h1 ((bk_free_cell_info r hr T c₁).mpr ⟨Or.inr hT1_eqB, Bool.eq_false_iff.mpr hnp1⟩)
        exact Bool.noConfusion
          (hinfo2.2.symm.trans (bk_paired_right_of_le r hr hT hrow hcol hT1_eqB hT2_eqB hp1))
      have hbd := (bkSwapFn_mem_ab_bounds r hr T c₂ h2).1
      change (T c₁).val ≤ (bkSwapFn r hr T c₂).val
      omega
    · rw [bkSwapFn_val_of_not_free r hr T c₁ h1, bkSwapFn_val_of_not_free r hr T c₂ h2]
      exact hT.1 c₁ c₂ hrow hcol
  · intro c₁ c₂ hrow hcol
    by_cases h1 : c₁.val.snd ∈ bkRowFreeCols r hr T c₁.val.fst
    · have hdown1 : (c₁.val.fst + 1, c₁.val.snd) ∈ lam.cells :=
        lam.up_left_mem (Nat.succ_le_of_lt hrow) (le_of_eq hcol) c₂.prop
      have hgt1 := bk_free_down_gt r hr hT h1 hdown1
      have hT2_gt : r + 1 < (T c₂).val := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrow) with hEq | hlt
        · have hcEq : c₂ = ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ :=
            Subtype.ext (Prod.ext hEq.symm hcol.symm)
          rw [hcEq]
          exact hgt1
        · exact lt_trans hgt1 (hT.2 ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ c₂ hlt hcol)
      have h2 := bk_not_free_of_ne r hr T c₂ (by omega) (by omega)
      rw [bkSwapFn_val_of_not_free r hr T c₂ h2]
      have hbd := (bkSwapFn_mem_ab_bounds r hr T c₁ h1).2
      change (bkSwapFn r hr T c₁).val < (T c₂).val
      omega
    · by_cases h2 : c₂.val.snd ∈ bkRowFreeCols r hr T c₂.val.fst
      · have hup2 : (c₂.val.fst - 1, c₂.val.snd) ∈ lam.cells :=
          lam.up_left_mem (Nat.sub_le _ _) le_rfl c₂.prop
        have hlt2 := bk_free_up_lt r hr hT h2 (by omega) hup2
        have hT1_lt : (T c₁).val < r := by
          rcases eq_or_lt_of_le (show c₁.val.fst ≤ c₂.val.fst - 1 by omega) with hEq | hlt
          · have hcEq : c₁ = ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ :=
              Subtype.ext (Prod.ext hEq hcol)
            rw [hcEq]
            exact hlt2
          · exact lt_trans (hT.2 c₁ ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ hlt hcol) hlt2
        rw [bkSwapFn_val_of_not_free r hr T c₁ h1]
        have hbd := (bkSwapFn_mem_ab_bounds r hr T c₂ h2).1
        change (T c₁).val < (bkSwapFn r hr T c₂).val
        omega
      · rw [bkSwapFn_val_of_not_free r hr T c₁ h1, bkSwapFn_val_of_not_free r hr T c₂ h2]
        exact hT.2 c₁ c₂ hrow hcol

private theorem bkSwapFn_paired_eq {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) (c : YoungBox lam) :
    bkIsPaired r hr (bkSwapFn r hr T) c = bkIsPaired r hr T c := by
  by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T c.val.fst
  · rw [((bk_free_cell_info r hr T c).mp hf).2, Bool.eq_false_iff]
    intro hp
    rcases bkSwapFn_mem_ab_of_free r hr T c hf with hA | hB
    · obtain ⟨hdown, hdownB⟩ := (bkIsPaired_a_iff r hr (bkSwapFn r hr T) c hA).mp hp
      have hgt := bk_free_down_gt r hr hT hf hdown
      have hnf := bk_not_free_of_ne r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ (by omega) (by omega)
      rw [bkSwapFn_val_of_not_free r hr T _ hnf] at hdownB
      have := congrArg Fin.val hdownB; dsimp only at this; omega
    · obtain ⟨hpos, hup, hupA⟩ := (bkIsPaired_b_iff r hr (bkSwapFn r hr T) c hB).mp hp
      have hlt := bk_free_up_lt r hr hT hf hpos hup
      have hnf := bk_not_free_of_ne r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩ (by omega) (by omega)
      rw [bkSwapFn_val_of_not_free r hr T _ hnf] at hupA
      have := congrArg Fin.val hupA; dsimp only at this; omega
  · have hEqc : bkSwapFn r hr T c = T c := bkSwapFn_val_of_not_free r hr T c hf
    by_cases hA : T c = ⟨r, Nat.lt_of_succ_lt hr⟩
    · apply Bool.eq_iff_iff.mpr
      rw [bkIsPaired_a_iff r hr _ c (hEqc.trans hA), bkIsPaired_a_iff r hr _ c hA]
      have hnf_down : c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst + 1) := fun hfd => by
        have hup : (c.val.fst + 1 - 1, c.val.snd) ∈ lam.cells := by
          simpa only [Nat.add_sub_cancel] using c.prop
        have hlt := bk_free_up_lt r hr hT hfd (Nat.succ_pos _) hup
        have hcEq : (⟨(c.val.fst + 1 - 1, c.val.snd), hup⟩ : YoungBox lam) = c :=
          Subtype.ext (Prod.ext (Nat.add_sub_cancel _ _) rfl)
        rw [hcEq, hA] at hlt; dsimp only at hlt; omega
      exact exists_congr fun hdown => by
        rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hnf_down]
    · by_cases hB : T c = ⟨r + 1, hr⟩
      · apply Bool.eq_iff_iff.mpr
        rw [bkIsPaired_b_iff r hr _ c (hEqc.trans hB), bkIsPaired_b_iff r hr _ c hB]
        have hnf_up : 0 < c.val.fst → c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst - 1) :=
          fun hpos hfu => by
            have hdown : (c.val.fst - 1 + 1, c.val.snd) ∈ lam.cells := by
              have hsub : c.val.fst - 1 + 1 = c.val.fst := by omega
              simpa only [hsub] using c.prop
            have hgt := bk_free_down_gt r hr hT hfu hdown
            have hcEq : (⟨(c.val.fst - 1 + 1, c.val.snd), hdown⟩ : YoungBox lam) = c :=
              Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
            rw [hcEq, hB] at hgt; dsimp only at hgt; omega
        exact and_congr_right fun hpos => exists_congr fun hup => by
          rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩ (hnf_up hpos)]
      · rw [bkIsPaired_eq_false_of_ne r hr _ c (hEqc.symm ▸ hA) (hEqc.symm ▸ hB),
          bkIsPaired_eq_false_of_ne r hr _ c hA hB]

private theorem bkSwapFn_freeCols_swap {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsFinSSYT T) (i : ℕ) :
    bkRowFreeACols r hr (bkSwapFn r hr T) i ∪ bkRowFreeBCols r hr (bkSwapFn r hr T) i =
      bkRowFreeCols r hr T i ∧
    (bkRowFreeACols r hr (bkSwapFn r hr T) i).card = (bkRowFreeBCols r hr T i).card ∧
    (bkRowFreeBCols r hr (bkSwapFn r hr T) i).card = (bkRowFreeACols r hr T i).card := by
  have hunion : bkRowFreeACols r hr (bkSwapFn r hr T) i ∪ bkRowFreeBCols r hr (bkSwapFn r hr T) i =
      bkRowFreeCols r hr T i := by
    ext j
    by_cases hc : (i, j) ∈ lam.cells
    · have h1 := bk_free_cell_info r hr (bkSwapFn r hr T) ⟨(i, j), hc⟩
      have h2 := bk_free_cell_info r hr T ⟨(i, j), hc⟩
      change j ∈ bkRowFreeCols r hr (bkSwapFn r hr T) i ↔ j ∈ bkRowFreeCols r hr T i
      dsimp only at h1 h2
      rw [h1, h2, bkSwapFn_paired_eq r hr hT]
      constructor
      · rintro ⟨hab, hnp⟩
        by_contra hnf
        have hnf' : j ∉ bkRowFreeCols r hr T i := fun hf => hnf (h2.mp hf)
        rw [bkSwapFn_val_of_not_free r hr T ⟨(i, j), hc⟩ hnf'] at hab
        exact hnf ⟨hab, hnp⟩
      · rintro ⟨hab, hnp⟩
        exact ⟨bkSwapFn_mem_ab_of_free r hr T ⟨(i, j), hc⟩ (h2.mpr ⟨hab, hnp⟩), hnp⟩
    · simp only [bkRowFreeCols, Finset.mem_union, bk_mem_freeACols_iff, bk_mem_freeBCols_iff]
      constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h hc
  have hcardA : (bkRowFreeACols r hr (bkSwapFn r hr T) i).card =
      (bkRowFreeBCols r hr T i).card := by
    by_cases hne : (bkRowFreeCols r hr T i).Nonempty
    · let lo := (bkRowFreeCols r hr T i).min' hne
      have hico := bk_freeCols_eq_Ico r hr hT i hne
      have hcard_tot : (bkRowFreeCols r hr T i).card =
          (bkRowFreeACols r hr T i).card + (bkRowFreeBCols r hr T i).card :=
        Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr T i)
      have hAeq : bkRowFreeACols r hr (bkSwapFn r hr T) i =
          Finset.Ico lo (lo + (bkRowFreeBCols r hr T i).card) := by
        ext j
        rw [bk_mem_freeACols_iff, Finset.mem_Ico]
        constructor
        · rintro ⟨hc, hTa, hnp⟩
          have hf : j ∈ bkRowFreeCols r hr T i :=
            hunion ▸ Finset.mem_union_left _
              ((bk_mem_freeACols_iff r hr (bkSwapFn r hr T) i j).mpr ⟨hc, hTa, hnp⟩)
          have hbounds := (hico j).mp hf
          refine ⟨hbounds.1, ?_⟩
          unfold bkSwapFn at hTa
          simp only [bkRowFreeCols] at hf
          simp only [hf, ↓reduceDIte] at hTa
          change (if j < lo + (bkRowFreeBCols r hr T i).card then _ else _) = _ at hTa
          by_contra hge
          simp only [hge, ↓reduceIte] at hTa
          have hval := congrArg Fin.val hTa; dsimp only at hval; omega
        · rintro ⟨h1, h2⟩
          have hf : j ∈ bkRowFreeCols r hr T i := (hico j).mpr ⟨h1, by omega⟩
          have hc : (i, j) ∈ lam.cells := by
            rcases Finset.mem_union.mp hf with ha | hb
            · exact ((bk_mem_freeACols_iff r hr T i j).mp ha).1
            · exact ((bk_mem_freeBCols_iff r hr T i j).mp hb).1
          have hnp : bkIsPaired r hr (bkSwapFn r hr T) ⟨(i, j), hc⟩ = false := by
            rw [bkSwapFn_paired_eq r hr hT]
            exact ((bk_free_cell_info r hr T ⟨(i, j), hc⟩).mp hf).2
          refine ⟨hc, ?_, hnp⟩
          unfold bkSwapFn
          simp only [bkRowFreeCols] at hf
          simp only [hf, ↓reduceDIte]
          change (if j < lo + (bkRowFreeBCols r hr T i).card then _ else _) = _
          simp only [h2, ↓reduceIte]
      rw [hAeq, Nat.card_Ico]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hB0 : bkRowFreeBCols r hr T i = ∅ :=
        Finset.subset_empty.mp (hne ▸ Finset.subset_union_right)
      have hA0 : bkRowFreeACols r hr (bkSwapFn r hr T) i = ∅ :=
        Finset.subset_empty.mp (hne ▸ hunion ▸ Finset.subset_union_left)
      rw [hA0, hB0]
  have htot1 : (bkRowFreeACols r hr (bkSwapFn r hr T) i).card +
      (bkRowFreeBCols r hr (bkSwapFn r hr T) i).card = (bkRowFreeCols r hr T i).card := by
    rw [← Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr (bkSwapFn r hr T) i), hunion]
  have htot2 : (bkRowFreeACols r hr T i).card + (bkRowFreeBCols r hr T i).card =
      (bkRowFreeCols r hr T i).card :=
    (Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr T i)).symm
  exact ⟨hunion, hcardA, by omega⟩

private def bkFinSwap {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m) :
    FinSSYT lam m → FinSSYT lam m :=
  fun T =>
    ⟨bkSwapFn r hr T.val,
      (mem_finSSYTFinset_iff _).mpr
        (bkSwapFn_isFinSSYT r hr ((mem_finSSYTFinset_iff _).mp T.prop))⟩

private theorem bkFinSwap_involutive {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : FinSSYT lam m) :
    bkFinSwap r hr (bkFinSwap r hr T) = T := by
  have hT : IsFinSSYT T.val := (mem_finSSYTFinset_iff _).mp T.prop
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  apply Subtype.ext
  funext c
  change bkSwapFn r hr (bkSwapFn r hr T.val) c = T.val c
  obtain ⟨hunion, _, hcardB⟩ := bkSwapFn_freeCols_swap r hr hT c.val.fst
  by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T.val c.val.fst
  · have hf' : c.val.snd ∈ bkRowFreeCols r hr (bkSwapFn r hr T.val) c.val.fst := by
      rw [bkRowFreeCols, hunion]
      exact hf
    let S := bkRowFreeCols r hr T.val c.val.fst
    let SA := bkRowFreeACols r hr T.val c.val.fst
    let lo := S.min' ⟨c.val.snd, hf⟩
    have hico := bk_freeCols_eq_Ico r hr hT c.val.fst ⟨c.val.snd, hf⟩
    have hSA_eq : SA = Finset.Ico lo (lo + SA.card) := by
      have hsub : SA ⊆ Finset.Ico lo (lo + SA.card) := by
        intro x hx
        have hxb := (hico x).mp (Finset.mem_union_left _ hx)
        refine Finset.mem_Ico.mpr ⟨hxb.1, ?_⟩
        have hdown : Finset.Ico lo (x + 1) ⊆ SA := by
          intro y hy
          have hyb := Finset.mem_Ico.mp hy
          have hyS : y ∈ S := (hico y).mpr ⟨hyb.1, by omega⟩
          rcases Finset.mem_union.mp hyS with hya | hyb'
          · exact hya
          · have hlt := bk_freeA_lt_freeB r hr hT c.val.fst x y hx hyb'
            omega
        have hcard := Finset.card_le_card hdown
        rw [Nat.card_Ico] at hcard
        omega
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Nat.card_Ico]
      omega
    have hval2 : bkSwapFn r hr (bkSwapFn r hr T.val) c =
        if c.val.snd < lo + SA.card then a else b := by
      let T' := bkSwapFn r hr T.val
      change bkSwapFn r hr T' c = _
      change c.val.snd ∈ bkRowFreeACols r hr T' c.val.fst ∪ bkRowFreeBCols r hr T' c.val.fst at hf'
      change (bkRowFreeBCols r hr T' c.val.fst).card = SA.card at hcardB
      unfold bkSwapFn
      rw [dite_eq_left hf', hcardB]
      have hminEq : (bkRowFreeACols r hr T' c.val.fst ∪
          bkRowFreeBCols r hr T' c.val.fst).min' ⟨c.val.snd, hf'⟩ = lo := by congr 1
      rw [hminEq]
    rw [hval2]
    split_ifs with hlt
    · have hcA : c.val.snd ∈ SA := hSA_eq ▸ Finset.mem_Ico.mpr ⟨((hico c.val.snd).mp hf).1, hlt⟩
      obtain ⟨hc, hTa, _⟩ := (bk_mem_freeACols_iff r hr T.val c.val.fst c.val.snd).mp hcA
      exact (show c = ⟨(c.val.fst, c.val.snd), hc⟩ from Subtype.ext (Prod.eta c.val).symm) ▸
        hTa.symm
    · have hcB : c.val.snd ∈ bkRowFreeBCols r hr T.val c.val.fst :=
        (Finset.mem_union.mp hf).resolve_left fun h =>
          hlt (Finset.mem_Ico.mp (hSA_eq ▸ (show c.val.snd ∈ SA from h))).2
      obtain ⟨hc, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T.val c.val.fst c.val.snd).mp hcB
      exact (show c = ⟨(c.val.fst, c.val.snd), hc⟩ from Subtype.ext (Prod.eta c.val).symm) ▸
        hTb.symm
  · have hf' : c.val.snd ∉ bkRowFreeCols r hr (bkSwapFn r hr T.val) c.val.fst := by
      rw [bkRowFreeCols, hunion]
      exact hf
    rw [bkSwapFn_val_of_not_free r hr _ c hf', bkSwapFn_val_of_not_free r hr _ c hf]

private theorem bkFinSwap_weight {lam : YoungDiagram} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : FinSSYT lam m) :
    finSSYTCount (bkFinSwap r hr T).val ⟨r, Nat.lt_of_succ_lt hr⟩ =
      finSSYTCount T.val ⟨r + 1, hr⟩ ∧
    finSSYTCount (bkFinSwap r hr T).val ⟨r + 1, hr⟩ =
      finSSYTCount T.val ⟨r, Nat.lt_of_succ_lt hr⟩ ∧
    (∀ a : Fin m, a.val ≠ r → a.val ≠ r + 1 →
      finSSYTCount (bkFinSwap r hr T).val a = finSSYTCount T.val a) := by
  have hT : IsFinSSYT T.val := (mem_finSSYTFinset_iff _).mp T.prop
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  have hpair_card_eq :
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = a ∧ bkIsPaired r hr T.val c = true).card =
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = b ∧ bkIsPaired r hr T.val c = true).card := by
    refine Finset.card_bij
      (fun c hc => ⟨(c.val.fst + 1, c.val.snd), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ((bkIsPaired_a_iff r hr T.val c hc.1).mp hc.2).1⟩) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨hdown, hTb⟩ := (bkIsPaired_a_iff r hr T.val c hc.1).mp hc.2
      refine ⟨hTb, (bkIsPaired_b_iff r hr T.val ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hTb).mpr ?_⟩
      have hup : (c.val.fst + 1 - 1, c.val.snd) ∈ lam.cells := by
        simpa only [Nat.add_sub_cancel] using c.prop
      have hcEq : (⟨(c.val.fst + 1 - 1, c.val.snd), hup⟩ : YoungBox lam) = c :=
        Subtype.ext (Prod.ext (Nat.add_sub_cancel _ _) rfl)
      exact ⟨Nat.succ_pos _, hup, hcEq.symm ▸ hc.1⟩
    · intro c₁ _ c₂ _ hEq
      have hp : (c₁.val.fst + 1, c₁.val.snd) = (c₂.val.fst + 1, c₂.val.snd) :=
        congrArg Subtype.val hEq
      exact Subtype.ext (Prod.ext (Nat.succ.inj (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hpos, hup, hTa⟩ := (bkIsPaired_b_iff r hr T.val c hc.1).mp hc.2
      let c' : YoungBox lam := ⟨(c.val.fst - 1, c.val.snd), hup⟩
      have hc'down : (c'.val.fst + 1, c'.val.snd) ∈ lam.cells := by
        have hsub : c.val.fst - 1 + 1 = c.val.fst := by omega
        simpa only [c', hsub] using c.prop
      have hc'Eq : (⟨(c'.val.fst + 1, c'.val.snd), hc'down⟩ : YoungBox lam) = c :=
        Subtype.ext (Prod.ext (Nat.sub_add_cancel hpos) rfl)
      refine ⟨c', ?_, hc'Eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hTa, (bkIsPaired_a_iff r hr T.val c' hTa).mpr ⟨hc'down, hc'Eq.symm ▸ hc.1⟩⟩
  have hcount_split : ∀ (U : YoungBox lam → Fin m) (val : Fin m),
      finSSYTCount U val =
        (Finset.univ.filter fun c : YoungBox lam =>
          U c = val ∧ bkIsPaired r hr U c = true).card +
        (Finset.univ.filter fun c : YoungBox lam =>
          U c = val ∧ bkIsPaired r hr U c = false).card := fun U val => by
    rw [finSSYTCount, ← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      cases bkIsPaired r hr U c <;> simp
    · rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hfree_sum : ∀ (U : YoungBox lam → Fin m) (val : Fin m) (cols : ℕ → Finset ℕ),
      (∀ i j, j ∈ cols i ↔
        ∃ h : (i, j) ∈ lam.cells, U ⟨(i, j), h⟩ = val ∧
          bkIsPaired r hr U ⟨(i, j), h⟩ = false) →
      (Finset.univ.filter fun c : YoungBox lam =>
        U c = val ∧ bkIsPaired r hr U c = false).card =
      ∑ i ∈ Finset.range (lam.colLen 0), (cols i).card := by
    intro U val cols hcols
    have hbij : (Finset.univ.filter fun c : YoungBox lam =>
        U c = val ∧ bkIsPaired r hr U c = false).card =
      ((Finset.range (lam.colLen 0)).biUnion fun i => (cols i).image fun j => (i, j)).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hlt : c.val.fst < lam.colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le _) c.prop)
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨c.val.fst, hlt, c.val.snd,
          (hcols c.val.fst c.val.snd).mpr ⟨c.prop, hc.1, hc.2⟩, Prod.eta c.val⟩
      · intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
        obtain ⟨i, _, j, hj, rfl⟩ := hp
        obtain ⟨hc, hUval, hnp⟩ := (hcols i j).mp hj
        exact ⟨⟨(i, j), hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUval, hnp⟩, rfl⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, hEq⟩ := h2
      exact hne (Prod.mk.inj hEq).1.symm
  have hpaired_same : ∀ (val : Fin m),
      (Finset.univ.filter fun c : YoungBox lam =>
        bkSwapFn r hr T.val c = val ∧ bkIsPaired r hr (bkSwapFn r hr T.val) c = true) =
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = val ∧ bkIsPaired r hr T.val c = true) := fun val => by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bkSwapFn_paired_eq r hr hT c]
    refine and_congr_left fun h2 => ?_
    have hnf : c.val.snd ∉ bkRowFreeCols r hr T.val c.val.fst := fun hf =>
      Bool.noConfusion (h2.symm.trans ((bk_free_cell_info r hr T.val c).mp hf).2)
    rw [bkSwapFn_val_of_not_free r hr T.val c hnf]
  refine ⟨?_, ?_, ?_⟩
  · change finSSYTCount (bkSwapFn r hr T.val) a = finSSYTCount T.val b
    rw [hcount_split _ a, hcount_split _ b, hpaired_same a, hpair_card_eq,
      hfree_sum _ a _ (bk_mem_freeACols_iff r hr _),
      hfree_sum _ b _ (bk_mem_freeBCols_iff r hr _)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bkSwapFn_freeCols_swap r hr hT i).2.1)
  · change finSSYTCount (bkSwapFn r hr T.val) b = finSSYTCount T.val a
    rw [hcount_split _ b, hcount_split _ a, hpaired_same b, ← hpair_card_eq,
      hfree_sum _ b _ (bk_mem_freeBCols_iff r hr _),
      hfree_sum _ a _ (bk_mem_freeACols_iff r hr _)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bkSwapFn_freeCols_swap r hr hT i).2.2)
  · intro x hxr hxrp
    unfold finSSYTCount
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change bkSwapFn r hr T.val c = x ↔ T.val c = x
    by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T.val c.val.fst
    · have hbd := bkSwapFn_mem_ab_bounds r hr T.val c hf
      refine iff_of_false (fun h => ?_)
        (fun h => bk_not_free_of_ne r hr T.val c (h ▸ hxr) (h ▸ hxrp) hf)
      rw [h] at hbd
      omega
    · rw [bkSwapFn_val_of_not_free r hr T.val c hf]

private def bkBound {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) : ℕ :=
  (lam.cells.sup fun c => T c.fst c.snd) + r + 2

private theorem bkBound_lt {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) :
    ∀ c ∈ lam, T c.fst c.snd < bkBound r T := by
  intro c hc
  have hle : T c.fst c.snd ≤ lam.cells.sup (fun x => T x.fst x.snd) :=
    Finset.le_sup (f := fun x : ℕ × ℕ => T x.fst x.snd) hc
  dsimp only [bkBound]; omega

private theorem bkSwapFn_val_indep {lam : YoungDiagram} {m₁ m₂ : ℕ} (r : ℕ)
    (hr₁ : r + 1 < m₁) (hr₂ : r + 1 < m₂)
    {T₁ : YoungBox lam → Fin m₁} {T₂ : YoungBox lam → Fin m₂}
    (hval : ∀ c, (T₁ c).val = (T₂ c).val) :
    (∀ c, bkIsPaired r hr₁ T₁ c = bkIsPaired r hr₂ T₂ c) ∧
    (∀ i, bkRowFreeACols r hr₁ T₁ i = bkRowFreeACols r hr₂ T₂ i) ∧
    (∀ i, bkRowFreeBCols r hr₁ T₁ i = bkRowFreeBCols r hr₂ T₂ i) ∧
    (∀ c, (bkSwapFn r hr₁ T₁ c).val = (bkSwapFn r hr₂ T₂ c).val) := by
  have hpair : ∀ c, bkIsPaired r hr₁ T₁ c = bkIsPaired r hr₂ T₂ c := by
    intro c
    unfold bkIsPaired
    have hEqA : (T₁ c = ⟨r, Nat.lt_of_succ_lt hr₁⟩) ↔ (T₂ c = ⟨r, Nat.lt_of_succ_lt hr₂⟩) := by
      simp only [Fin.ext_iff, hval c]
    have hEqB : (T₁ c = ⟨r + 1, hr₁⟩) ↔ (T₂ c = ⟨r + 1, hr₂⟩) := by
      simp only [Fin.ext_iff, hval c]
    by_cases ha : T₁ c = ⟨r, Nat.lt_of_succ_lt hr₁⟩
    · have ha₂ := hEqA.mp ha
      simp only [ha, ha₂, ↓reduceIte]
      split_ifs with hd
      · simp only [Fin.ext_iff, hval ⟨(c.val.fst + 1, c.val.snd), hd⟩]
      · rfl
    · have ha₂ : T₂ c ≠ ⟨r, Nat.lt_of_succ_lt hr₂⟩ := fun h => ha (hEqA.mpr h)
      simp only [ha, ha₂, ↓reduceIte]
      by_cases hb : T₁ c = ⟨r + 1, hr₁⟩
      · have hb₂ := hEqB.mp hb
        simp only [hb, hb₂, ↓reduceIte]
        split_ifs with hpos hu
        · simp only [Fin.ext_iff, hval ⟨(c.val.fst - 1, c.val.snd), hu⟩]
        · rfl
        · rfl
      · have hb₂ : T₂ c ≠ ⟨r + 1, hr₂⟩ := fun h => hb (hEqB.mpr h)
        simp only [hb, hb₂, ↓reduceIte]
  have hfreeA : ∀ i, bkRowFreeACols r hr₁ T₁ i = bkRowFreeACols r hr₂ T₂ i := by
    intro i; ext j
    rw [bk_mem_freeACols_iff, bk_mem_freeACols_iff]
    constructor <;> rintro ⟨hc, hT, hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).symm.trans (congrArg Fin.val hT)), (hpair _).symm.trans hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).trans (congrArg Fin.val hT)), (hpair _).trans hnp⟩
  have hfreeB : ∀ i, bkRowFreeBCols r hr₁ T₁ i = bkRowFreeBCols r hr₂ T₂ i := by
    intro i; ext j
    rw [bk_mem_freeBCols_iff, bk_mem_freeBCols_iff]
    constructor <;> rintro ⟨hc, hT, hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).symm.trans (congrArg Fin.val hT)), (hpair _).symm.trans hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).trans (congrArg Fin.val hT)), (hpair _).trans hnp⟩
  refine ⟨hpair, hfreeA, hfreeB, fun c => ?_⟩
  unfold bkSwapFn
  have hA := hfreeA c.val.fst
  have hB := hfreeB c.val.fst
  by_cases hj : c.val.snd ∈ bkRowFreeACols r hr₁ T₁ c.val.fst ∪ bkRowFreeBCols r hr₁ T₁ c.val.fst
  · have hj₂ : c.val.snd ∈ bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        bkRowFreeBCols r hr₂ T₂ c.val.fst := by
      rw [← hA, ← hB]; exact hj
    simp only [hj, hj₂, ↓reduceDIte]
    have hmin : (bkRowFreeACols r hr₁ T₁ c.val.fst ∪
        bkRowFreeBCols r hr₁ T₁ c.val.fst).min' ⟨c.val.snd, hj⟩ =
      (bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        bkRowFreeBCols r hr₂ T₂ c.val.fst).min' ⟨c.val.snd, hj₂⟩ := by
      congr 1; rw [hA, hB]
    rw [hmin, hB]
    split_ifs <;> rfl
  · have hj₂ : c.val.snd ∉ bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        bkRowFreeBCols r hr₂ T₂ c.val.fst := by
      rw [← hA, ← hB]; exact hj
    simp only [hj, hj₂, ↓reduceDIte]
    exact hval c

private theorem rename_swap_adj_schurPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : YoungDiagram) (r : ℕ) (hr : r + 1 < m) :
    MvPolynomial.rename (Equiv.swap (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) ⟨r + 1, hr⟩)
      (schurPoly R m lam) = schurPoly R m lam := by
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  rw [schurPoly_eq_sum_finSSYT, map_sum]
  refine Finset.sum_equiv
    { toFun := bkFinSwap r hr
      invFun := bkFinSwap r hr
      left_inv := bkFinSwap_involutive r hr
      right_inv := bkFinSwap_involutive r hr }
    (fun _ => by simp only [Finset.mem_univ]) fun T _ => ?_
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  change (∏ c : YoungBox lam,
      (MvPolynomial.X (Equiv.swap a b (T.val c)) : MvPolynomial (Fin m) R)) =
    ∏ c : YoungBox lam, MvPolynomial.X ((bkFinSwap r hr T).val c)
  rw [MvPolynomial.prod_X_eq_monomial_count Finset.univ (fun c => Equiv.swap a b (T.val c)),
    MvPolynomial.prod_X_eq_monomial_count Finset.univ (bkFinSwap r hr T).val]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext x
  change (Finset.univ.filter fun c : YoungBox lam => Equiv.swap a b (T.val c) = x).card =
    finSSYTCount (bkFinSwap r hr T).val x
  obtain ⟨hwA, hwB, hwOther⟩ := bkFinSwap_weight r hr T
  have hfilter : (Finset.univ.filter fun c : YoungBox lam => Equiv.swap a b (T.val c) = x) =
      Finset.univ.filter fun c : YoungBox lam => T.val c = Equiv.swap a b x := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.swap a b).eq_symm_apply.symm
  rw [hfilter]
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left]; exact hwA.symm
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right]; exact hwB.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact (hwOther x (fun h => hxa (Fin.ext h)) (fun h => hxb (Fin.ext h))).symm

end BenderKnuthPrivate

public section

/-! ### 1. Bender–Knuth involution and `S_m`-symmetry of `YoungTableaux.schurPoly` -/

/-- E. A. Bender and D. E. Knuth's (1972) computable adjacent-letter involution swapping the
multiplicities of `r` and `r + 1` in a semistandard Young tableau. -/
def benderKnuthSwap {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) :
    SemistandardYoungTableau lam :=
  finSSYTToTableau (bkFinSwap r (by dsimp only [bkBound]; omega)
    (tableauToFinSSYT T (bkBound_lt r T)))

private theorem benderKnuthSwap_eq_at_bound {lam : YoungDiagram} (r m : ℕ) (hr : r + 1 < m)
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    benderKnuthSwap r T = finSSYTToTableau (bkFinSwap r hr (tableauToFinSSYT T hT)) := by
  ext i j
  by_cases h : (i, j) ∈ lam
  · unfold benderKnuthSwap
    rw [finSSYTToTableau_apply_mem _ h, finSSYTToTableau_apply_mem _ h]
    exact (bkSwapFn_val_indep r (by dsimp only [bkBound]; omega) hr
      (T₁ := (tableauToFinSSYT T (bkBound_lt r T)).val)
      (T₂ := (tableauToFinSSYT T hT).val) (fun _ => rfl)).2.2.2 ⟨(i, j), h⟩
  · rw [(benderKnuthSwap r T).zeros h, (finSSYTToTableau _).zeros h]

/-- `benderKnuthSwap r` is an involution on `SemistandardYoungTableau lam`. -/
theorem benderKnuthSwap_involutive (lam : YoungDiagram) (r : ℕ) :
    Function.Involutive (benderKnuthSwap (lam := lam) r) := by
  intro T
  let M := max (bkBound r T) (bkBound r (benderKnuthSwap r T))
  have hrM : r + 1 < M := lt_of_lt_of_le (by dsimp only [bkBound]; omega) (le_max_left _ _)
  have hT : ∀ c ∈ lam, T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r T c hc) (le_max_left _ _)
  have hS : ∀ c ∈ lam, benderKnuthSwap r T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r (benderKnuthSwap r T) c hc) (le_max_right _ _)
  rw [benderKnuthSwap_eq_at_bound r M hrM (benderKnuthSwap r T) hS]
  have hstep : tableauToFinSSYT (benderKnuthSwap r T) hS =
      bkFinSwap r hrM (tableauToFinSSYT T hT) := by
    apply finSSYTToTableau_injective
    rw [finSSYTToTableau_tableauToFinSSYT, benderKnuthSwap_eq_at_bound r M hrM T hT]
  rw [hstep, bkFinSwap_involutive r hrM (tableauToFinSSYT T hT),
    finSSYTToTableau_tableauToFinSSYT]

/-- Exact letter-multiplicity swap for `benderKnuthSwap`: counts of `r` and `r + 1` are exchanged
while all other letter counts are preserved. -/
theorem benderKnuthSwap_count (lam : YoungDiagram) (r : ℕ) (T : SemistandardYoungTableau lam)
    (a : ℕ) :
    (lam.cells.filter fun c => benderKnuthSwap r T c.fst c.snd = a).card =
      (lam.cells.filter fun c => T c.fst c.snd = Equiv.swap r (r + 1) a).card := by
  let M := max (bkBound r T) (a + 1)
  have hrM : r + 1 < M := lt_of_lt_of_le (by dsimp only [bkBound]; omega) (le_max_left _ _)
  have hT : ∀ c ∈ lam, T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r T c hc) (le_max_left _ _)
  have hBK := benderKnuthSwap_eq_at_bound r M hrM T hT
  obtain ⟨hwA, hwB, hwOther⟩ := bkFinSwap_weight r hrM (tableauToFinSSYT T hT)
  have haM : a < M := lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right _ _)
  rw [hBK, card_cells_finSSYTToTableau_eq _ a haM]
  by_cases har : a = r
  · have hfin : (⟨a, haM⟩ : Fin M) = ⟨r, Nat.lt_of_succ_lt hrM⟩ := Fin.ext har
    rw [hfin]
    conv_rhs => rw [har, Equiv.swap_apply_left, ← finSSYTToTableau_tableauToFinSSYT T hT]
    rw [card_cells_finSSYTToTableau_eq _ (r + 1) hrM]
    exact hwA
  · by_cases harp : a = r + 1
    · have hfin : (⟨a, haM⟩ : Fin M) = ⟨r + 1, hrM⟩ := Fin.ext harp
      rw [hfin]
      conv_rhs => rw [harp, Equiv.swap_apply_right, ← finSSYTToTableau_tableauToFinSSYT T hT]
      rw [card_cells_finSSYTToTableau_eq _ r (Nat.lt_of_succ_lt hrM)]
      exact hwB
    · conv_rhs =>
        rw [Equiv.swap_apply_of_ne_of_ne har harp, ← finSSYTToTableau_tableauToFinSSYT T hT]
      rw [card_cells_finSSYTToTableau_eq _ a haM]
      exact hwOther ⟨a, haM⟩ har harp

/-- `benderKnuthSwap r` preserves the entry bound `< m` whenever `r + 1 < m`. -/
theorem benderKnuthSwap_lt {lam : YoungDiagram} {r m : ℕ} (hr : r + 1 < m)
    {T : SemistandardYoungTableau lam} (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    ∀ c ∈ lam, benderKnuthSwap r T c.fst c.snd < m := by
  intro c hc
  rw [benderKnuthSwap_eq_at_bound r m hr T hT, finSSYTToTableau_apply_mem _ hc]
  exact ((bkFinSwap r hr (tableauToFinSSYT T hT)).val ⟨(c.fst, c.snd), hc⟩).isLt

/-- `benderKnuthSwap r` fixes every entry outside `{r, r + 1}`. -/
theorem benderKnuthSwap_entry_of_ne {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (h1 : T i j ≠ r) (h2 : T i j ≠ r + 1) :
    benderKnuthSwap r T i j = T i j := by
  by_cases h : (i, j) ∈ lam
  · unfold benderKnuthSwap
    rw [finSSYTToTableau_apply_mem _ h]
    let hr : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
    let U := (tableauToFinSSYT T (bkBound_lt r T)).val
    have hnf : j ∉ bkRowFreeCols r hr U i := by
      intro hf
      rcases ((bk_free_cell_info r hr U ⟨(i, j), h⟩).mp hf).1 with hA | hB
      · exact h1 (congrArg Fin.val hA)
      · exact h2 (congrArg Fin.val hB)
    exact congrArg Fin.val (bkSwapFn_val_of_not_free r hr U ⟨(i, j), h⟩ hnf)
  · rw [(benderKnuthSwap r T).zeros h, T.zeros h]

/-- `benderKnuthSwap r` fixes every vertically paired `(r, r + 1)` column. -/
theorem benderKnuthSwap_paired_fixed {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (hdown : (i + 1, j) ∈ lam)
    (hr : T i j = r) (hr1 : T (i + 1) j = r + 1) :
    benderKnuthSwap r T i j = r ∧ benderKnuthSwap r T (i + 1) j = r + 1 := by
  have hup : (i, j) ∈ lam := lam.up_left_mem (Nat.le_succ i) le_rfl hdown
  let hrb : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
  let U := (tableauToFinSSYT T (bkBound_lt r T)).val
  have hU1 : U ⟨(i, j), hup⟩ = ⟨r, Nat.lt_of_succ_lt hrb⟩ := Fin.ext hr
  have hU2 : U ⟨(i + 1, j), hdown⟩ = ⟨r + 1, hrb⟩ := Fin.ext hr1
  have hp1 : bkIsPaired r hrb U ⟨(i, j), hup⟩ = true :=
    (bkIsPaired_a_iff r hrb U ⟨(i, j), hup⟩ hU1).mpr ⟨hdown, hU2⟩
  have hp2 : bkIsPaired r hrb U ⟨(i + 1, j), hdown⟩ = true :=
    (bkIsPaired_b_iff r hrb U ⟨(i + 1, j), hdown⟩ hU2).mpr
      ⟨Nat.succ_pos i, hup, by simpa only [Nat.add_sub_cancel] using hU1⟩
  have hnf1 : j ∉ bkRowFreeCols r hrb U i := fun hf =>
    Bool.noConfusion (hp1.symm.trans ((bk_free_cell_info r hrb U ⟨(i, j), hup⟩).mp hf).2)
  have hnf2 : j ∉ bkRowFreeCols r hrb U (i + 1) := fun hf =>
    Bool.noConfusion (hp2.symm.trans ((bk_free_cell_info r hrb U ⟨(i + 1, j), hdown⟩).mp hf).2)
  unfold benderKnuthSwap
  rw [finSSYTToTableau_apply_mem _ hup, finSSYTToTableau_apply_mem _ hdown]
  exact ⟨(congrArg Fin.val (bkSwapFn_val_of_not_free r hrb U ⟨(i, j), hup⟩ hnf1)).trans hr,
    (congrArg Fin.val (bkSwapFn_val_of_not_free r hrb U ⟨(i + 1, j), hdown⟩ hnf2)).trans hr1⟩

/-- Row-wise free-letter count swap for `benderKnuthSwap r`: in each row `i`, the number of
unpaired `r`s in `benderKnuthSwap r T` equals the number of unpaired `r + 1`s in `T`. -/
theorem benderKnuthSwap_row_free_count {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    ((lam.row i).filter fun c =>
      benderKnuthSwap r T c.fst c.snd = r ∧
        ¬ ((c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1)).card =
      ((lam.row i).filter fun c =>
        T c.fst c.snd = r + 1 ∧ ¬ (0 < c.fst ∧ T (c.fst - 1) c.snd = r)).card := by
  let hrb : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
  let U := (tableauToFinSSYT T (bkBound_lt r T)).val
  have hU_ssyt : IsFinSSYT U :=
    (mem_finSSYTFinset_iff U).mp (tableauToFinSSYT T (bkBound_lt r T)).prop
  have hswap := (bkSwapFn_freeCols_swap r hrb hU_ssyt i).2.1
  have hL : ((lam.row i).filter fun c =>
      benderKnuthSwap r T c.fst c.snd = r ∧
        ¬ ((c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1)).card =
      (bkRowFreeACols r hrb (bkSwapFn r hrb U) i).card := by
    refine Finset.card_bij (fun c _ => c.snd) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, YoungDiagram.mem_row_iff] at hc
      obtain ⟨⟨hcm, hrow⟩, hr_eq, hnotp⟩ := hc
      have hcell : (i, c.snd) ∈ lam.cells := by rw [← hrow]; exact hcm
      rw [bk_mem_freeACols_iff]
      have hval : bkSwapFn r hrb U ⟨(i, c.snd), hcell⟩ = ⟨r, Nat.lt_of_succ_lt hrb⟩ := by
        apply Fin.ext
        rw [hrow] at hr_eq
        exact (finSSYTToTableau_apply_mem
          (bkFinSwap r hrb (tableauToFinSSYT T (bkBound_lt r T))) hcell).symm.trans hr_eq
      refine ⟨hcell, hval, Bool.eq_false_iff.mpr fun hp => hnotp ?_⟩
      obtain ⟨hd, hval2⟩ := (bkIsPaired_a_iff r hrb _ _ hval).mp hp
      rw [hrow]
      refine ⟨hd, ?_⟩
      unfold benderKnuthSwap
      rw [finSSYTToTableau_apply_mem _ hd]
      exact congrArg Fin.val hval2
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₁).1).2
      have h2 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₂).1).2
      exact Prod.ext (h1.trans h2.symm) hEq
    · intro j hj
      obtain ⟨hcell, hval, hnp⟩ := (bk_mem_freeACols_iff r hrb _ i j).mp hj
      refine ⟨(i, j),
        Finset.mem_filter.mpr ⟨YoungDiagram.mem_row_iff.mpr ⟨hcell, rfl⟩, ?_, ?_⟩, rfl⟩
      · unfold benderKnuthSwap
        rw [finSSYTToTableau_apply_mem _ hcell]
        exact congrArg Fin.val hval
      · rintro ⟨hdown, hval2⟩
        have hEq2 : bkSwapFn r hrb U ⟨(i + 1, j), hdown⟩ = ⟨r + 1, hrb⟩ := by
          apply Fin.ext
          exact (finSSYTToTableau_apply_mem
            (bkFinSwap r hrb (tableauToFinSSYT T (bkBound_lt r T))) hdown).symm.trans hval2
        have hp : bkIsPaired r hrb (bkSwapFn r hrb U) ⟨(i, j), hcell⟩ = true :=
          (bkIsPaired_a_iff r hrb _ _ hval).mpr ⟨hdown, hEq2⟩
        exact Bool.noConfusion (hp.symm.trans hnp)
  have hR : ((lam.row i).filter fun c =>
      T c.fst c.snd = r + 1 ∧ ¬ (0 < c.fst ∧ T (c.fst - 1) c.snd = r)).card =
      (bkRowFreeBCols r hrb U i).card := by
    refine Finset.card_bij (fun c _ => c.snd) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, YoungDiagram.mem_row_iff] at hc
      obtain ⟨⟨hcm, hrow⟩, hr1_eq, hnotp⟩ := hc
      have hcell : (i, c.snd) ∈ lam.cells := by rw [← hrow]; exact hcm
      rw [bk_mem_freeBCols_iff]
      have hval : U ⟨(i, c.snd), hcell⟩ = ⟨r + 1, hrb⟩ := Fin.ext (hrow ▸ hr1_eq)
      refine ⟨hcell, hval, Bool.eq_false_iff.mpr fun hp => hnotp ?_⟩
      obtain ⟨hpos, _, hval2⟩ := (bkIsPaired_b_iff r hrb U _ hval).mp hp
      rw [hrow]; exact ⟨hpos, congrArg Fin.val hval2⟩
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₁).1).2
      have h2 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₂).1).2
      exact Prod.ext (h1.trans h2.symm) hEq
    · intro j hj
      obtain ⟨hcell, hval, hnp⟩ := (bk_mem_freeBCols_iff r hrb U i j).mp hj
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨YoungDiagram.mem_row_iff.mpr ⟨hcell, rfl⟩,
        congrArg Fin.val hval, ?_⟩, rfl⟩
      rintro ⟨hpos, hval2⟩
      have hup : (i - 1, j) ∈ lam.cells := lam.up_left_mem (Nat.sub_le i 1) le_rfl hcell
      have hp : bkIsPaired r hrb U ⟨(i, j), hcell⟩ = true :=
        (bkIsPaired_b_iff r hrb U _ hval).mpr ⟨hpos, hup, Fin.ext hval2⟩
      exact Bool.noConfusion (hp.symm.trans hnp)
  rw [hL, hR, hswap]

/-- Direct combinatorial `S_m`-symmetry of `YoungTableaux.schurPoly R m lam` (proved via
`benderKnuthSwap` on adjacent transpositions) over every commutative ring `R`. -/
theorem isSymmetric_schurPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) :
    (schurPoly R m lam).IsSymmetric := by
  intro σ
  cases m with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim σ 1
    rw [hσ]
    change MvPolynomial.rename id (schurPoly R 0 lam) = schurPoly R 0 lam
    exact MvPolynomial.rename_id_apply _
  | succ n =>
    have hmem :
        σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    refine Submonoid.closure_induction ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact rename_swap_adj_schurPoly R (n + 1) lam i.val (Nat.succ_lt_succ i.isLt)
    · change MvPolynomial.rename id (schurPoly R (n + 1) lam) = schurPoly R (n + 1) lam
      exact MvPolynomial.rename_id_apply _
    · intro τ₁ τ₂ _ _ ih₁ ih₂
      change MvPolynomial.rename (⇑τ₁ ∘ ⇑τ₂) (schurPoly R (n + 1) lam) = schurPoly R (n + 1) lam
      rw [← MvPolynomial.rename_rename, ih₂, ih₁]

/-! ### 2. Pieri's (1893) horizontal and vertical rules -/

/-- Skew diagram `mu / lam` is a horizontal `d`-strip: `lam ≤ mu`, at most one box per column,
and `mu.card = lam.card + d`. -/
@[expose] def IsHorizStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen (i + 1) ≤ lam.rowLen i) ∧ mu.card = lam.card + d

instance instDecidableIsHorizStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsHorizStrip lam mu d) :=
  let N := max (lam.col 0).card (mu.col 0).card
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin N, (mu.row (i.val + 1)).card ≤ (lam.row i.val).card) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : N = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [N, YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < N
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · rw [rowLen_eq_zero_of_colLen_le mu (by omega)]
        exact Nat.zero_le _)

/-- Skew diagram `mu / lam` is a vertical `d`-strip: `lam ≤ mu`, at most one box per row,
and `mu.card = lam.card + d`. -/
@[expose] def IsVertStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen i ≤ lam.rowLen i + 1) ∧ mu.card = lam.card + d

instance instDecidableIsVertStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsVertStrip lam mu d) :=
  let N := max (lam.col 0).card (mu.col 0).card
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin N, (mu.row i.val).card ≤ (lam.row i.val).card + 1) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : N = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [N, YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < N
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · rw [rowLen_eq_zero_of_colLen_le mu (by omega)]
        exact Nat.zero_le _)

end

section PieriPrivate

private abbrev IsPieriStrip (horiz : Bool) (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  if horiz then IsHorizStrip lam mu d else IsVertStrip lam mu d

private def pieriRel {m : ℕ} (horiz : Bool) (a b : Fin m) : Prop :=
  if horiz then a ≤ b else b < a

private theorem pieriRel_trans {m : ℕ} {horiz : Bool} {a b c : Fin m}
    (h1 : pieriRel horiz a b) (h2 : pieriRel horiz b c) : pieriRel horiz a c := by
  cases horiz
  · exact lt_trans h2 h1
  · exact le_trans h1 h2

private def pieriInsertList {m : ℕ} (rows : List (List (Fin m))) :
    List (Fin m) → List (List (Fin m))
  | [] => rows
  | x :: xs => pieriInsertList (insertP true rows x) xs

private theorem pieriInsertList_append {m : ℕ} (rows : List (List (Fin m))) (l₁ l₂ : List (Fin m)) :
    pieriInsertList rows (l₁ ++ l₂) = pieriInsertList (pieriInsertList rows l₁) l₂ := by
  induction l₁ generalizing rows with
  | nil => rfl
  | cons a t ih => exact ih (insertP true rows a)

private theorem pieriInsertList_eq_dropLast_getLast {m : ℕ} (rows : List (List (Fin m)))
    (l : List (Fin m)) (hne : l ≠ []) :
    pieriInsertList rows l =
      insertP true (pieriInsertList rows l.dropLast) (l.getLast hne) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [pieriInsertList_append]; rfl

private theorem pieriInsertList_valid {m : ℕ} :
    ∀ (l : List (Fin m)) {rows : List (List (Fin m))}, ValidTab true rows →
      ValidTab true (pieriInsertList rows l)
  | [], _, h => h
  | x :: xs, rows, h => pieriInsertList_valid xs (insertP_spec true rows x h).left

private theorem pieriInsertList_count {m : ℕ} :
    ∀ (l : List (Fin m)) {rows : List (List (Fin m))}, ValidTab true rows → ∀ (a : Fin m),
      (pieriInsertList rows l).flatten.count a = rows.flatten.count a + l.count a
  | [], _, _, a => by simp only [pieriInsertList, List.count_nil, add_zero]
  | x :: xs, rows, h, a => by
    have hstep := insertP_spec true rows x h
    have hcnt : ((insertP true rows x).map (List.count a)).sum =
        (rows.map (List.count a)).sum + if x = a then 1 else 0 :=
      hstep.right.right.right.right a
    simp only [pieriInsertList, pieriInsertList_count xs hstep.left a,
      List.count_flatten, hcnt, List.count_cons, beq_iff_eq]
    split_ifs <;> omega

private theorem pieriInsert_shape_inc {m : ℕ} (rows : List (List (Fin m)))
    (h : ValidTab true rows) (x : Fin m) :
    let res := insertP true rows x
    let pos := insertPos true rows x
    let hv := (insertP_spec true rows x h).left
    pos.snd = (rowsToYoungDiagram rows h).rowLen pos.fst ∧
    (rowsToYoungDiagram res hv).rowLen pos.fst = (rowsToYoungDiagram rows h).rowLen pos.fst + 1 ∧
    (∀ i, i ≠ pos.fst →
      (rowsToYoungDiagram res hv).rowLen i = (rowsToYoungDiagram rows h).rowLen i) ∧
    (rowsToYoungDiagram res hv).card = (rowsToYoungDiagram rows h).card + 1 := by
  obtain ⟨hv, hr_le, hr_lt, hr_eq, _⟩ := insertP_spec true rows x h
  by_cases hlt : (insertPos true rows x).fst < rows.length
  · obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
    have hrow : (rowsToYoungDiagram rows h).rowLen (insertPos true rows x).fst =
        (rows[(insertPos true rows x).fst]'hlt).length := by
      rw [rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    refine ⟨hc_eq.trans hrow.symm, ?_, fun i hi => ?_, by
      rw [rowsToYoungDiagram_card, rowsToYoungDiagram_card, insertP_sum_length]⟩
    · rw [hrow, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, hmap_eq,
        List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hlt),
        Option.getD_some, hc_eq]
    · rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
        rowsToYoungDiagram_rowLens, hmap_eq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
  · have heq := le_antisymm hr_le (not_lt.mp hlt)
    obtain ⟨hc_eq, hmap_eq⟩ := hr_eq heq
    have hrow : (rowsToYoungDiagram rows h).rowLen (insertPos true rows x).fst = 0 := by
      rw [rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none]
    refine ⟨hc_eq.trans hrow.symm, ?_, fun i hi => ?_, by
      rw [rowsToYoungDiagram_card, rowsToYoungDiagram_card, insertP_sum_length]⟩
    · rw [hrow, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, hmap_eq, heq,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
        rowsToYoungDiagram_rowLens, hmap_eq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD]
      by_cases hilt : i < rows.length
      · rw [List.getElem?_append_left (by simpa using hilt)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem exists_skew_row_of_card_gt {lam mu : YoungDiagram}
    (hle : ∀ i, lam.rowLen i ≤ mu.rowLen i) (hcard : lam.card < mu.card) :
    ∃ i < mu.colLen 0, lam.rowLen i < mu.rowLen i := by
  by_contra hno
  have hall : ∀ i < mu.colLen 0, mu.rowLen i = lam.rowLen i := fun i hi => by
    have hnot : ¬ lam.rowLen i < mu.rowLen i := fun hlt => hno ⟨i, hi, hlt⟩
    exact le_antisymm (not_lt.mp hnot) (hle i)
  have hcard_le : mu.card ≤ lam.card := by
    rw [card_eq_sum_range_rowLen mu le_rfl,
      card_eq_sum_range_rowLen lam (le_max_left (lam.colLen 0) (mu.colLen 0))]
    calc
      ∑ i ∈ Finset.range (mu.colLen 0), mu.rowLen i
          = ∑ i ∈ Finset.range (mu.colLen 0), lam.rowLen i :=
        Finset.sum_congr rfl fun i hi => hall i (Finset.mem_range.mp hi)
      _ ≤ ∑ i ∈ Finset.range (max (lam.colLen 0) (mu.colLen 0)), lam.rowLen i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))
  omega

/-- Unified extremal skew row finder: smallest skew row (`horiz = true`, horizontal strip) or
largest skew row (`horiz = false`, vertical strip). -/
private def findSkewRow (horiz : Bool) (lam mu : YoungDiagram) : ℕ :=
  let idxs := if horiz then List.range (mu.colLen 0) else (List.range (mu.colLen 0)).reverse
  (idxs.find? fun i => decide (lam.rowLen i < mu.rowLen i)).getD 0

private theorem findSkewRow_spec (horiz : Bool) {lam mu : YoungDiagram} {d : ℕ}
    (hstrip : IsPieriStrip horiz lam mu (d + 1)) :
    let r := findSkewRow horiz lam mu
    r < mu.colLen 0 ∧
    lam.rowLen r < mu.rowLen r ∧
    (∀ i, (if horiz then i < r else r < i) → lam.rowLen i = mu.rowLen i) ∧
    mu.rowLen (r + 1) < mu.rowLen r := by
  have hle : ∀ i, lam.rowLen i ≤ mu.rowLen i := by
    cases horiz <;> exact le_iff_forall_rowLen_le.mp hstrip.1
  have hcard : lam.card < mu.card := by
    cases horiz <;> (have := hstrip.2.2; omega)
  obtain ⟨i₀, hi₀, hlt₀⟩ := exists_skew_row_of_card_gt hle hcard
  let idxs := if horiz then List.range (mu.colLen 0) else (List.range (mu.colLen 0)).reverse
  cases hfind : idxs.find? (fun i => decide (lam.rowLen i < mu.rowLen i)) with
  | none =>
    have hmem₀ : i₀ ∈ idxs := by
      cases horiz
      · exact List.mem_reverse.mpr (List.mem_range.mpr hi₀)
      · exact List.mem_range.mpr hi₀
    exact absurd (decide_eq_true hlt₀) (List.find?_eq_none.mp hfind i₀ hmem₀)
  | some r =>
    have hr_lt : r < mu.colLen 0 := by
      have hmem := List.mem_of_find?_eq_some hfind
      cases horiz
      · exact List.mem_range.mp (List.mem_reverse.mp hmem)
      · exact List.mem_range.mp hmem
    have hr_pred : lam.rowLen r < mu.rowLen r := by
      simpa only [decide_eq_true_eq] using List.find?_some hfind
    have hr_ext : ∀ i, (if horiz then i < r else r < i) → lam.rowLen i = mu.rowLen i := by
      intro i hi
      obtain ⟨_, k, hk, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
      cases horiz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi
        by_cases hilt : i < mu.colLen 0
        · simp only [idxs, Bool.false_eq_true, ↓reduceIte, List.length_reverse,
            List.length_range] at hk
          have hget' : mu.colLen 0 - 1 - k = r := by
            simp only [idxs, Bool.false_eq_true, ↓reduceIte, List.getElem_reverse,
              List.length_range, List.getElem_range] at hget
            exact hget
          let j := mu.colLen 0 - 1 - i
          have hnot := hbefore j (show mu.colLen 0 - 1 - i < k by omega)
          simp only [idxs, Bool.false_eq_true, ↓reduceIte, List.getElem_reverse,
            List.length_range, List.getElem_range, Bool.not_eq_true',
            decide_eq_false_iff_not, not_lt] at hnot
          have hj_eq : mu.colLen 0 - 1 - j = i :=
            show mu.colLen 0 - 1 - (mu.colLen 0 - 1 - i) = i by omega
          rw [hj_eq] at hnot
          exact le_antisymm (hle i) hnot
        · have h0 := rowLen_eq_zero_of_colLen_le mu (not_lt.mp hilt)
          have hle_i := hle i
          omega
      · simp only [↓reduceIte] at hi
        simp only [idxs, ↓reduceIte, List.length_range, List.getElem_range] at hk hget hbefore
        have hnot := hbefore i (by omega)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnot
        exact le_antisymm (hle i) hnot
    have hr_corner : mu.rowLen (r + 1) < mu.rowLen r := by
      cases horiz
      · rw [← hr_ext (r + 1) (Nat.lt_succ_self r)]
        exact lt_of_le_of_lt (lam.rowLen_anti _ _ (Nat.le_succ r)) hr_pred
      · exact lt_of_le_of_lt (hstrip.2.1 r) hr_pred
    have hr_eq : findSkewRow horiz lam mu = r := by
      dsimp only [findSkewRow, idxs]
      rw [hfind, Option.getD_some]
    dsimp only
    rw [hr_eq]
    exact ⟨hr_lt, hr_pred, hr_ext, hr_corner⟩

private theorem pieriInsertList_inj_of_lastRow {m : ℕ} (horiz : Bool) (lam : YoungDiagram)
    (hlast : ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows)
      (l : List (Fin m)) (hlen : l.length = d) (_hpw : l.Pairwise (pieriRel horiz)) (hd : 0 < d),
      (insertPos true (pieriInsertList rows l.dropLast)
        (l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd)))).fst =
        findSkewRow horiz (rowsToYoungDiagram rows h)
          (rowsToYoungDiagram (pieriInsertList rows l) (pieriInsertList_valid l h))) :
    ∀ (k : ℕ) (r₁ r₂ : List (List (Fin m))) (h₁ : ValidTab true r₁)
      (h₂ : ValidTab true r₂) (l₁ l₂ : List (Fin m)),
      rowsToYoungDiagram r₁ h₁ = lam → rowsToYoungDiagram r₂ h₂ = lam →
      l₁.length = k → l₂.length = k →
      l₁.Pairwise (pieriRel horiz) → l₂.Pairwise (pieriRel horiz) →
      pieriInsertList r₁ l₁ = pieriInsertList r₂ l₂ → r₁ = r₂ ∧ l₁ = l₂ := by
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ _ _ l₁ l₂ _ _ hl1 hl2 _ _ heq
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2] at heq ⊢
    exact ⟨heq, rfl⟩
  | succ k' ih =>
    intro r₁ r₂ h₁ h₂ l₁ l₂ hs₁ hs₂ hl1 hl2 hpw1 hpw2 heq
    have hne1 : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne2 : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsp1 := (List.dropLast_append_getLast hne1).symm
    have hsp2 := (List.dropLast_append_getLast hne2).symm
    have hf1 := hlast (k' + 1) r₁ h₁ l₁ hl1 hpw1 (Nat.succ_pos k')
    have hf2 := hlast (k' + 1) r₂ h₂ l₂ hl2 hpw2 (Nat.succ_pos k')
    have hshape_eq : rowsToYoungDiagram (pieriInsertList r₁ l₁) (pieriInsertList_valid l₁ h₁) =
        rowsToYoungDiagram (pieriInsertList r₂ l₂) (pieriInsertList_valid l₂ h₂) :=
      ext_rowLen fun _ => by simp only [rowsToYoungDiagram_rowLen, heq]
    rw [hs₁, hshape_eq] at hf1; rw [hs₂] at hf2
    have hr_eq : (insertPos true (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1)).fst =
        (insertPos true (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2)).fst :=
      hf1.trans hf2.symm
    have hins_eq : insertP true (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1) =
        insertP true (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2) := by
      rw [← pieriInsertList_eq_dropLast_getLast r₁ l₁ hne1,
        ← pieriInsertList_eq_dropLast_getLast r₂ l₂ hne2, heq]
    have hun1 := unbumpFromRow_insertP true (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1)
      (pieriInsertList_valid _ h₁)
    have hun2 := unbumpFromRow_insertP true (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2)
      (pieriInsertList_valid _ h₂)
    rw [hins_eq, hr_eq] at hun1
    have hpair := Option.some.inj (hun1.symm.trans hun2)
    obtain ⟨hr_prev, hinit_eq⟩ := ih r₁ r₂ h₁ h₂ l₁.dropLast l₂.dropLast hs₁ hs₂
      (by simp only [List.length_dropLast, hl1]; omega)
      (by simp only [List.length_dropLast, hl2]; omega)
      (List.pairwise_append.mp (hsp1 ▸ hpw1)).1
      (List.pairwise_append.mp (hsp2 ▸ hpw2)).1
      (Prod.mk.inj hpair).1
    exact ⟨hr_prev, by rw [hsp1, hsp2, hinit_eq, (Prod.mk.inj hpair).2]⟩

private theorem pairwise_append_singleton_of_getLast {α : Type*} {R : α → α → Prop}
    {d' : ℕ} {l' : List α} (hl'_len : l'.length = d') (hl'_pw : l'.Pairwise R) (y : α)
    (hstep : ∀ (d'' : ℕ), d' = d'' + 1 →
      ∀ (hl'_ne : l' ≠ []), R (l'.getLast hl'_ne) y ∧
        (∀ a ∈ l'.dropLast, R a (l'.getLast hl'_ne) → R a y)) :
    (l' ++ [y]).Pairwise R := by
  rw [List.pairwise_append]
  refine ⟨hl'_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton.mp hb]
  cases d' with
  | zero => rw [List.eq_nil_of_length_eq_zero hl'_len] at ha; exact nomatch ha
  | succ d'' =>
    have hl'_ne : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hlast, hdrop⟩ := hstep d'' rfl hl'_ne
    have hsp := (List.dropLast_append_getLast hl'_ne).symm
    have ha' : a ∈ l'.dropLast ++ [l'.getLast hl'_ne] := hsp ▸ ha
    rw [List.mem_append, List.mem_singleton] at ha'
    rcases ha' with hd | rfl
    · exact hdrop a hd ((List.pairwise_append.mp (hsp ▸ hl'_pw)).2.2 a hd (l'.getLast hl'_ne)
        List.mem_cons_self)
    · exact hlast

private theorem pieriInsertList_succ_decomp {m : ℕ} {R : Fin m → Fin m → Prop}
    {d' : ℕ} (rows : List (List (Fin m))) (h : ValidTab true rows)
    (l : List (Fin m)) (hlen : l.length = d' + 1) (hpw : l.Pairwise R) :
    ∃ (hl_ne : l ≠ []),
      let init := l.dropLast
      let last := l.getLast hl_ne
      let mid := pieriInsertList rows init
      let hmid_v := pieriInsertList_valid init h
      let fin := insertP true mid last
      let pos := insertPos true mid last
      let hfin_v := (insertP_spec true mid last hmid_v).left
      l = init ++ [last] ∧
      init.length = d' ∧
      init.Pairwise R ∧
      pieriInsertList rows l = fin ∧
      (rowsToYoungDiagram fin hfin_v).rowLen pos.fst =
        (rowsToYoungDiagram mid hmid_v).rowLen pos.fst + 1 ∧
      (∀ i, i ≠ pos.fst →
        (rowsToYoungDiagram fin hfin_v).rowLen i = (rowsToYoungDiagram mid hmid_v).rowLen i) ∧
      (rowsToYoungDiagram fin hfin_v).card = (rowsToYoungDiagram mid hmid_v).card + 1 := by
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl_split : l = l.dropLast ++ [l.getLast hl_ne] := (List.dropLast_append_getLast hl_ne).symm
  have hinit_len : l.dropLast.length = d' := by simp only [List.length_dropLast, hlen]; omega
  have hinit_pw : l.dropLast.Pairwise R := (List.pairwise_append.mp (hl_split ▸ hpw)).1
  have hres_eq : pieriInsertList rows l =
      insertP true (pieriInsertList rows l.dropLast) (l.getLast hl_ne) :=
    pieriInsertList_eq_dropLast_getLast rows l hl_ne
  obtain ⟨_, hinc_r, hinc_other, hinc_sz⟩ :=
    pieriInsert_shape_inc (pieriInsertList rows l.dropLast) (pieriInsertList_valid l.dropLast h)
      (l.getLast hl_ne)
  exact ⟨hl_ne, hl_split, hinit_len, hinit_pw, hres_eq, hinc_r, hinc_other, hinc_sz⟩

/-- Unified forward direction for horizontal (`horiz = true`) and vertical (`horiz = false`) Pieri
insertion. -/
private theorem pieriInsertList_forward {m : ℕ} (horiz : Bool) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows)
      (l : List (Fin m)) (hlen : l.length = d), l.Pairwise (pieriRel horiz) →
      let res := pieriInsertList rows l
      let hv := pieriInsertList_valid l h
      IsPieriStrip horiz (rowsToYoungDiagram rows h) (rowsToYoungDiagram res hv) d ∧
        (∀ (hd : 0 < d),
          let init := l.dropLast
          let last := l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd))
          let r_last := (insertPos true (pieriInsertList rows init) last).fst
          r_last = findSkewRow horiz (rowsToYoungDiagram rows h) (rowsToYoungDiagram res hv)) := by
  intro d
  induction d with
  | zero =>
    intro rows h l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    refine ⟨?_, fun hd => absurd hd (Nat.not_lt_zero _)⟩
    cases horiz
    · exact ⟨le_rfl, fun _ => Nat.le_succ _, rfl⟩
    · exact ⟨le_rfl, fun i => (rowsToYoungDiagram rows h).rowLen_anti _ _ (Nat.le_succ i), rfl⟩
  | succ d' ih =>
    intro rows h l hlen hpw
    obtain ⟨hl_ne, hl_split, hinit_len, hinit_pw, hres_eq, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriInsertList_succ_decomp rows h l hlen hpw
    set init := l.dropLast
    set last := l.getLast hl_ne
    obtain ⟨hstrip_prev, hext_prev⟩ := ih rows h init hinit_len hinit_pw
    set mid := pieriInsertList rows init
    have hmid_v : ValidTab true mid := pieriInsertList_valid init h
    set fin := insertP true mid last
    set pos := insertPos true mid last
    have hfin_v : ValidTab true fin := (insertP_spec true mid last hmid_v).left
    change (rowsToYoungDiagram fin hfin_v).rowLen pos.fst =
      (rowsToYoungDiagram mid hmid_v).rowLen pos.fst + 1 at hinc_r
    change ∀ i, i ≠ pos.fst → (rowsToYoungDiagram fin hfin_v).rowLen i =
      (rowsToYoungDiagram mid hmid_v).rowLen i at hinc_other
    change (rowsToYoungDiagram fin hfin_v).card =
      (rowsToYoungDiagram mid hmid_v).card + 1 at hinc_sz
    have hle_prev : ∀ i, (rowsToYoungDiagram rows h).rowLen i ≤
        (rowsToYoungDiagram mid hmid_v).rowLen i := by
      cases horiz <;> exact le_iff_forall_rowLen_le.mp hstrip_prev.1
    have hunchanged : ∀ k, (if horiz then k < pos.fst else pos.fst ≤ k) →
        (rowsToYoungDiagram rows h).rowLen k = (rowsToYoungDiagram mid hmid_v).rowLen k := by
      intro k hk
      cases d' with
      | zero =>
        have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hinit_len
        simp only [rowsToYoungDiagram_rowLen, mid, hinit_nil, pieriInsertList]
      | succ d'' =>
        have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by omega)
        let prev_last := init.getLast hinit_ne
        have hmid_eq : mid = insertP true (pieriInsertList rows init.dropLast) prev_last :=
          pieriInsertList_eq_dropLast_getLast rows init hinit_ne
        have hrel : pieriRel horiz prev_last last :=
          (List.pairwise_append.mp (hl_split ▸ hpw)).2.2 prev_last
            (List.getLast_mem hinit_ne) last List.mem_cons_self
        have hr_prev_eq : (insertPos true (pieriInsertList rows init.dropLast) prev_last).fst =
            findSkewRow horiz (rowsToYoungDiagram rows h) (rowsToYoungDiagram mid hmid_v) :=
          hext_prev (Nat.succ_pos d'')
        cases horiz
        · have hbump := insertPos_colRel_comparison true (pieriInsertList rows init.dropLast)
            prev_last last (pieriInsertList_valid init.dropLast h).left.left hrel
          have hr_gt : findSkewRow false (rowsToYoungDiagram rows h)
              (rowsToYoungDiagram mid hmid_v) < pos.fst := by
            rw [← hr_prev_eq]
            simpa only [pos, hmid_eq] using hbump.1
          exact (findSkewRow_spec false hstrip_prev).2.2.1 k (lt_of_lt_of_le hr_gt hk)
        · have hbump := insertPos_path_comparison true (pieriInsertList rows init.dropLast)
            prev_last last (pieriInsertList_valid init.dropLast h) hrel
          have hr_le : pos.fst ≤ findSkewRow true (rowsToYoungDiagram rows h)
              (rowsToYoungDiagram mid hmid_v) := by
            rw [← hr_prev_eq]
            simpa only [pos, hmid_eq] using hbump.1
          exact (findSkewRow_spec true hstrip_prev).2.2.1 k (lt_of_lt_of_le hk hr_le)
    have hle_fin : rowsToYoungDiagram rows h ≤ rowsToYoungDiagram fin hfin_v :=
      le_iff_forall_rowLen_le.mpr fun i => by
        by_cases hi : i = pos.fst
        · rw [hi, hinc_r]
          exact le_trans (hle_prev _) (Nat.le_succ _)
        · rw [hinc_other i hi]
          exact hle_prev i
    have hstrip_fin : IsPieriStrip horiz (rowsToYoungDiagram rows h)
        (rowsToYoungDiagram fin hfin_v) (d' + 1) := by
      cases horiz
      · refine ⟨hle_fin, fun i => ?_, ?_⟩
        · by_cases hi : i = pos.fst
          · rw [hi, hinc_r, ← hunchanged pos.fst le_rfl]
          · rw [hinc_other i hi]
            exact hstrip_prev.2.1 i
        · rw [hinc_sz, hstrip_prev.2.2]
          omega
      · refine ⟨hle_fin, fun i => ?_, ?_⟩
        · by_cases hi : i + 1 = pos.fst
          · have hfin_le : (rowsToYoungDiagram fin hfin_v).rowLen (i + 1) ≤
                (rowsToYoungDiagram fin hfin_v).rowLen i :=
              (rowsToYoungDiagram fin hfin_v).rowLen_anti _ _ (Nat.le_succ i)
            have hmid_eq_row := hunchanged i (show i < pos.fst by omega)
            rw [hi, hinc_r, hinc_other i (by omega), ← hmid_eq_row] at hfin_le
            rwa [hi, hinc_r]
          · rw [hinc_other (i + 1) hi]
            exact hstrip_prev.2.1 i
        · rw [hinc_sz, hstrip_prev.2.2]
          omega
    have hshape_eq : rowsToYoungDiagram (pieriInsertList rows l) (pieriInsertList_valid l h) =
        rowsToYoungDiagram fin hfin_v :=
      ext_rowLen fun _ => by simp only [rowsToYoungDiagram_rowLen, hres_eq, fin, mid]
    refine ⟨hshape_eq ▸ hstrip_fin, fun _ => ?_⟩
    rw [hshape_eq]
    have hext_fin := findSkewRow_spec horiz hstrip_fin
    cases horiz
    · refine le_antisymm ?_ ?_
      · by_contra hgt
        have heq_r := hext_fin.2.2.1 pos.fst (not_le.mp hgt)
        rw [hinc_r, ← hunchanged pos.fst le_rfl] at heq_r
        omega
      · by_contra hgt
        have hgt_r := not_le.mp hgt
        have hlt_s := hext_fin.2.1
        rw [hinc_other _ (ne_of_gt hgt_r), ← hunchanged _ (le_of_lt hgt_r)] at hlt_s
        exact lt_irrefl _ hlt_s
    · refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt_r := not_le.mp hgt
        have hlt_s := hext_fin.2.1
        rw [hinc_other _ (ne_of_lt hlt_r), ← hunchanged _ hlt_r] at hlt_s
        exact lt_irrefl _ hlt_s
      · by_contra hgt
        have heq_r := hext_fin.2.2.1 pos.fst (not_le.mp hgt)
        have hge_r := hle_prev pos.fst
        rw [hinc_r] at heq_r
        omega

private theorem pieriUninsert_corner_step {m : ℕ} (rows : List (List (Fin m)))
    (h : ValidTab true rows) (r : ℕ) (hr_lt : r < (rowsToYoungDiagram rows h).colLen 0)
    (hr_corner : (rowsToYoungDiagram rows h).rowLen (r + 1) <
      (rowsToYoungDiagram rows h).rowLen r) :
    let mu := rowsToYoungDiagram rows h
    ∃ (hr_rows : r < rows.length) (prev : List (List (Fin m))) (y : Fin m)
      (hprev_v : ValidTab true prev),
      insertP true prev y = rows ∧
      insertPos true prev y = (r, (rows[r]'hr_rows).length - 1) ∧
      mu.rowLen r = (rowsToYoungDiagram prev hprev_v).rowLen r + 1 ∧
      (∀ i, i ≠ r → mu.rowLen i = (rowsToYoungDiagram prev hprev_v).rowLen i) ∧
      mu.card = (rowsToYoungDiagram prev hprev_v).card + 1 := by
  let mu := rowsToYoungDiagram rows h
  have hr_rows : r < rows.length := by simpa only [mu, rowsToYoungDiagram_colLen_zero] using hr_lt
  have hr_corner_rows : ∀ h1 : r + 1 < rows.length, rows[r + 1].length < rows[r].length := by
    intro h1
    rw [rowsToYoungDiagram_rowLen, rowsToYoungDiagram_rowLen] at hr_corner
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_rows,
      List.getElem?_eq_getElem h1, Option.getD_some] using hr_corner
  obtain ⟨prev, y, _, hprev_v, hins_prev, hpos_prev, _⟩ :=
    unbumpFromRow_spec true r rows h hr_rows hr_corner_rows
  obtain ⟨_, hinc_r, hinc_other, hinc_sz⟩ := pieriInsert_shape_inc prev hprev_v y
  have hr_eq : (insertPos true prev y).fst = r := congrArg Prod.fst hpos_prev
  have hshape_fin : rowsToYoungDiagram (insertP true prev y)
      (insertP_spec true prev y hprev_v).left = mu :=
    ext_rowLen fun _ => by simp only [mu, rowsToYoungDiagram_rowLen, hins_prev]
  rw [hshape_fin] at hinc_r hinc_other hinc_sz
  rw [hr_eq] at hinc_r hinc_other
  exact ⟨hr_rows, prev, y, hprev_v, hins_prev, hpos_prev, hinc_r, hinc_other, hinc_sz⟩

/-- Unified backward direction for horizontal (`horiz = true`) and vertical (`horiz = false`) Pieri
uninsertion. -/
private theorem pieriUninsert_backward {m : ℕ} (horiz : Bool) (lam : YoungDiagram) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows),
      IsPieriStrip horiz lam (rowsToYoungDiagram rows h) d →
      ∃ (base : List (List (Fin m))) (hb : ValidTab true base) (l : List (Fin m)),
        rowsToYoungDiagram base hb = lam ∧
        l.length = d ∧
        l.Pairwise (pieriRel horiz) ∧
        pieriInsertList base l = rows := by
  intro d
  induction d with
  | zero =>
    intro rows h hstrip
    have hle : ∀ i, lam.rowLen i ≤ (rowsToYoungDiagram rows h).rowLen i := by
      cases horiz <;> exact le_iff_forall_rowLen_le.mp hstrip.1
    have hcard : (rowsToYoungDiagram rows h).card = lam.card := by
      cases horiz <;> exact hstrip.2.2
    exact ⟨rows, h, [], eq_of_rowLen_le_and_card_eq hle hcard, rfl, List.Pairwise.nil, rfl⟩
  | succ d' ih =>
    intro rows h hstrip
    set mu := rowsToYoungDiagram rows h
    set r := findSkewRow horiz lam mu
    obtain ⟨hr_lt, hr_skew, hr_ext, hr_corner⟩ := findSkewRow_spec horiz hstrip
    change r < mu.colLen 0 at hr_lt
    change lam.rowLen r < mu.rowLen r at hr_skew
    change ∀ i, (if horiz then i < r else r < i) → lam.rowLen i = mu.rowLen i at hr_ext
    change mu.rowLen (r + 1) < mu.rowLen r at hr_corner
    obtain ⟨hr_rows, prev, y, hprev_v, hins_prev, hpos_prev, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriUninsert_corner_step rows h r hr_lt hr_corner
    change mu.rowLen r = (rowsToYoungDiagram prev hprev_v).rowLen r + 1 at hinc_r
    change ∀ i, i ≠ r → mu.rowLen i = (rowsToYoungDiagram prev hprev_v).rowLen i at hinc_other
    change mu.card = (rowsToYoungDiagram prev hprev_v).card + 1 at hinc_sz
    have hle_mu : ∀ i, lam.rowLen i ≤ mu.rowLen i := by
      cases horiz <;> exact le_iff_forall_rowLen_le.mp hstrip.1
    have hle_prev : lam ≤ rowsToYoungDiagram prev hprev_v :=
      le_iff_forall_rowLen_le.mpr fun i => by
        by_cases hi : i = r
        · subst hi
          omega
        · rw [← hinc_other i hi]
          exact hle_mu i
    have hstrip_prev : IsPieriStrip horiz lam (rowsToYoungDiagram prev hprev_v) d' := by
      cases horiz
      · refine ⟨hle_prev, fun i => ?_, ?_⟩
        · by_cases hi : i = r
          · subst hi
            have hsr : mu.rowLen r ≤ lam.rowLen r + 1 := hstrip.2.1 r
            omega
          · rw [← hinc_other i hi]
            exact hstrip.2.1 i
        · have hsc : mu.card = lam.card + (d' + 1) := hstrip.2.2
          omega
      · refine ⟨hle_prev, fun i => ?_, ?_⟩
        · by_cases hi : i + 1 = r
          · rw [← hi] at hinc_r
            have hsr : mu.rowLen (i + 1) ≤ lam.rowLen i := hstrip.2.1 i
            omega
          · rw [← hinc_other (i + 1) hi]
            exact hstrip.2.1 i
        · have hsc : mu.card = lam.card + (d' + 1) := hstrip.2.2
          omega
    obtain ⟨base, hbase_v, l', hbase_eq, hl'_len, hl'_pw, hl'_ins⟩ := ih prev hprev_v hstrip_prev
    have hl_pw : (l' ++ [y]).Pairwise (pieriRel horiz) := by
      refine pairwise_append_singleton_of_getLast hl'_len hl'_pw y ?_
      intro d'' hd' hl'_ne
      subst hd'
      let prev_last := l'.getLast hl'_ne
      have hlast_rel : pieriRel horiz prev_last y := by
        let base_mid := pieriInsertList base l'.dropLast
        have hbm_v : ValidTab true base_mid := pieriInsertList_valid l'.dropLast hbase_v
        have hprev_eq : prev = insertP true base_mid prev_last := by
          rw [← hl'_ins]
          exact pieriInsertList_eq_dropLast_getLast base l' hl'_ne
        have hr_prev_eq : (insertPos true base_mid prev_last).fst =
            findSkewRow horiz (rowsToYoungDiagram base hbase_v)
              (rowsToYoungDiagram prev hprev_v) := by
          have hf := (pieriInsertList_forward horiz (d'' + 1) base hbase_v l' hl'_len hl'_pw).2
            (Nat.succ_pos d'')
          have hshape_p :
              rowsToYoungDiagram (pieriInsertList base l') (pieriInsertList_valid l' hbase_v) =
                rowsToYoungDiagram prev hprev_v :=
            ext_rowLen fun _ => by simp only [rowsToYoungDiagram_rowLen, hl'_ins]
          rwa [hshape_p] at hf
        by_contra hnot
        cases horiz
        · have hple : prev_last ≤ y := not_lt.mp hnot
          have hhb := insertPos_path_comparison true base_mid prev_last y hbm_v hple
          have hr_prev_lt_r : (insertPos true base_mid prev_last).fst < r := by
            rw [hr_prev_eq, hbase_eq]
            have hmax_p := findSkewRow_spec false hstrip_prev
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
            · have hlt_p := hmax_p.2.1
              rw [← heq] at hlt_p
              have hsr : mu.rowLen r ≤ lam.rowLen r + 1 := hstrip.2.1 r
              omega
            · have hlt_p := hmax_p.2.1
              rw [← hinc_other _ (ne_of_gt hgt), ← hr_ext _ hgt] at hlt_p
              exact lt_irrefl _ hlt_p
          have hr_y : (insertPos true prev y).fst = r := congrArg Prod.fst hpos_prev
          have hr_le : r ≤ (insertPos true base_mid prev_last).fst := by
            rw [← hr_y]
            simpa only [← hprev_eq] using hhb.1
          omega
        · have hy_lt : y < prev_last := not_le.mp hnot
          have hvb := insertPos_colRel_comparison true base_mid prev_last y hbm_v.left.left hy_lt
          obtain ⟨hcol_bm, hinc_bm, _, _⟩ := pieriInsert_shape_inc base_mid hbm_v prev_last
          have hshape_bm : rowsToYoungDiagram (insertP true base_mid prev_last)
              (insertP_spec true base_mid prev_last hbm_v).left =
              rowsToYoungDiagram prev hprev_v :=
            ext_rowLen fun _ => by simp only [rowsToYoungDiagram_rowLen, ← hprev_eq]
          rw [hshape_bm] at hinc_bm
          have hcol_y : (insertPos true prev y).snd = mu.rowLen r - 1 := by
            rw [hpos_prev]
            dsimp only
            rw [rowsToYoungDiagram_rowLen, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hr_rows, Option.getD_some]
          have hr_prev_ge : r ≤ (insertPos true base_mid prev_last).fst := by
            rw [hr_prev_eq, hbase_eq]
            by_contra hlt_p
            have hmin_p := findSkewRow_spec true hstrip_prev
            have hlt_s := hmin_p.2.1
            rw [← hinc_other _ (ne_of_lt (not_le.mp hlt_p)), ← hr_ext _ (not_le.mp hlt_p)] at hlt_s
            exact lt_irrefl _ hlt_s
          have hc_le : (insertPos true prev y).snd ≤ (insertPos true base_mid prev_last).snd := by
            simpa only [← hprev_eq] using hvb.2
          rcases eq_or_lt_of_le hr_prev_ge with heq_r | hgt_r
          · rw [← heq_r] at hinc_bm hcol_bm
            omega
          · have hprev_le_mu : (rowsToYoungDiagram prev hprev_v).rowLen
                (insertPos true base_mid prev_last).fst ≤ mu.rowLen (r + 1) := by
              rw [← hinc_other _ (ne_of_gt hgt_r)]
              exact mu.rowLen_anti _ _ (Nat.succ_le_of_lt hgt_r)
            have hle_lam := hstrip.2.1 r
            omega
      exact ⟨hlast_rel, fun _ _ ha => pieriRel_trans ha hlast_rel⟩
    refine ⟨base, hbase_v, l' ++ [y], hbase_eq,
      by rw [List.length_append, List.length_singleton, hl'_len], hl_pw, ?_⟩
    rw [pieriInsertList_append, hl'_ins]
    exact hins_prev

private theorem schurPoly_mul_sum_eq_sum_strip {α : Type*} (R : Type u) [CommRing R]
    (m : ℕ) (horiz : Bool) (lam : YoungDiagram) (d : ℕ) (S : Finset α)
    (toList : α → List (Fin m)) (monom : α → MvPolynomial (Fin m) R)
    [DecidablePred fun p : Nat.Partition (lam.card + d) =>
      IsPieriStrip horiz lam (YoungDiagram.ofPartition p) d]
    (hspec : ∀ x ∈ S, (toList x).length = d ∧ (toList x).Pairwise (pieriRel horiz) ∧
      monom x = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : Fin m => (toList x).count a) 1)
    (hinj_list : ∀ x₁ ∈ S, ∀ x₂ ∈ S, toList x₁ = toList x₂ → x₁ = x₂)
    (hsurj_list : ∀ l : List (Fin m), l.length = d → l.Pairwise (pieriRel horiz) →
      ∃ x ∈ S, toList x = l) :
    schurPoly R m lam * ∑ x ∈ S, monom x =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsPieriStrip horiz lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition p) := by
  simp_rw [schurPoly_eq_sum_finSSYT]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : FinSSYT lam m, α) hp =>
      let rows' := pieriInsertList (ssytToRows p.fst) (toList p.snd)
      have hv' := pieriInsertList_valid (toList p.snd) (ssytToRows_valid p.fst)
      have hx := hspec p.snd (Finset.mem_sigma.mp hp).2
      have hst := (pieriInsertList_forward horiz d (ssytToRows p.fst) (ssytToRows_valid p.fst)
        (toList p.snd) hx.1 hx.2.1).1
      have hcard : (rowsToYoungDiagram rows' hv').card = lam.card + d := by
        rw [rowsToYoungDiagram_ssytToRows] at hst
        cases horiz <;> exact hst.2.2
      ⟨(rowsToYoungDiagram rows' hv').toPartition hcard, rowsToSSYT rows' hv' (by
        rw [YoungDiagram.ofPartition_toPartition hcard, rowsToYoungDiagram_rowLens])⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    have hx := hspec p.snd (Finset.mem_sigma.mp hp).2
    have hst := (pieriInsertList_forward horiz d (ssytToRows p.fst) (ssytToRows_valid p.fst)
      (toList p.snd) hx.1 hx.2.1).1
    rw [rowsToYoungDiagram_ssytToRows] at hst
    rwa [YoungDiagram.ofPartition_toPartition]
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hrows_eq : pieriInsertList (ssytToRows p₁.fst) (toList p₁.snd) =
        pieriInsertList (ssytToRows p₂.fst) (toList p₂.snd) := by
      have hT_eq := congrArg
        (fun q : Σ part : Nat.Partition (lam.card + d), FinSSYT (YoungDiagram.ofPartition part) m =>
          ssytToRows q.snd) hEq
      simpa only [ssytToRows_rowsToSSYT] using hT_eq
    have hx₁ := (Finset.mem_sigma.mp hp₁).2
    have hx₂ := (Finset.mem_sigma.mp hp₂).2
    obtain ⟨hl1, hpw1, _⟩ := hspec p₁.snd hx₁
    obtain ⟨hl2, hpw2, _⟩ := hspec p₂.snd hx₂
    obtain ⟨hr_eq, hl_eq⟩ := pieriInsertList_inj_of_lastRow horiz lam
      (fun k rows h l hlen hpw hk => (pieriInsertList_forward horiz k rows h l hlen hpw).2 hk)
      d (ssytToRows p₁.fst) (ssytToRows p₂.fst)
      (ssytToRows_valid p₁.fst) (ssytToRows_valid p₂.fst) (toList p₁.snd) (toList p₂.snd)
      (rowsToYoungDiagram_ssytToRows p₁.fst) (rowsToYoungDiagram_ssytToRows p₂.fst)
      hl1 hl2 hpw1 hpw2 hrows_eq
    have hT_eq : p₁.fst = p₂.fst := by
      rw [← rowsToSSYT_ssytToRows p₁.fst, ← rowsToSSYT_ssytToRows p₂.fst]
      congr 1
    exact Sigma.ext hT_eq (heq_of_eq (hinj_list p₁.snd hx₁ p₂.snd hx₂ hl_eq))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
    obtain ⟨base, hbase_v, l, hbase_eq, hl_len, hl_pw, hl_ins⟩ :=
      pieriUninsert_backward horiz lam d (ssytToRows q.snd) (ssytToRows_valid q.snd)
        ((rowsToYoungDiagram_ssytToRows q.snd).symm ▸ hq)
    obtain ⟨x, hxS, hx_eq⟩ := hsurj_list l hl_len hl_pw
    let T : FinSSYT lam m := rowsToSSYT base hbase_v
      ((rowsToYoungDiagram_rowLens base hbase_v).symm.trans
        (congrArg YoungDiagram.rowLens hbase_eq))
    refine ⟨⟨T, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hxS⟩, ?_⟩
    have hrows_ins : pieriInsertList (ssytToRows T) (toList x) = ssytToRows q.snd := by
      dsimp only [T]
      rw [ssytToRows_rowsToSSYT, hx_eq, hl_ins]
    have hdiag : rowsToYoungDiagram (pieriInsertList (ssytToRows T) (toList x))
        (pieriInsertList_valid (toList x) (ssytToRows_valid T)) =
        YoungDiagram.ofPartition q.fst := by
      apply ext_rowLen
      intro i
      rw [rowsToYoungDiagram_rowLen, hrows_ins,
        ← rowsToYoungDiagram_rowLen _ (ssytToRows_valid q.snd), rowsToYoungDiagram_ssytToRows]
    have hpart_eq : (rowsToYoungDiagram (pieriInsertList (ssytToRows T) (toList x))
        (pieriInsertList_valid (toList x) (ssytToRows_valid T))).toPartition
          (hdiag ▸ YoungDiagram.card_ofPartition q.fst) = q.fst :=
      YoungDiagram.equivPartition.symm.injective (Subtype.ext (by
        change YoungDiagram.ofPartition _ = YoungDiagram.ofPartition q.fst
        rw [YoungDiagram.ofPartition_toPartition]
        exact hdiag))
    rcases q with ⟨part, U⟩
    dsimp only at hpart_eq hrows_ins ⊢
    refine Sigma.ext hpart_eq ?_
    have hU : ∀ (p₁ p₂ : Nat.Partition (lam.card + d)) (hp : p₁ = p₂)
        (A : FinSSYT (YoungDiagram.ofPartition p₁) m)
        (B : FinSSYT (YoungDiagram.ofPartition p₂) m),
        ssytToRows A = ssytToRows B → HEq A B := by
      rintro _ _ rfl A B hEq
      exact heq_of_eq (by
        rw [← rowsToSSYT_ssytToRows A, ← rowsToSSYT_ssytToRows B]
        congr 1)
    refine hU _ _ hpart_eq _ _ ?_
    rw [ssytToRows_rowsToSSYT]
    exact hrows_ins
  · intro p hp
    dsimp only
    rw [MvPolynomial.prod_X_eq_monomial_count Finset.univ p.fst.val,
      MvPolynomial.prod_X_eq_monomial_count Finset.univ]
    conv_lhs => rw [(hspec p.snd (Finset.mem_sigma.mp hp).2).2.2]
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
    ext a
    change finSSYTCount p.fst.val a + (toList p.snd).count a = finSSYTCount _ a
    rw [finSSYTCount_eq_flatten_count p.fst a, finSSYTCount_eq_flatten_count _ a,
      ssytToRows_rowsToSSYT, pieriInsertList_count (toList p.snd) (ssytToRows_valid p.fst) a]

private theorem hsymm_eq_sum_monotone (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial.hsymm (Fin m) R d =
      ∑ f ∈ (Finset.univ : Finset (Fin d → Fin m)).filter
          (fun f => ∀ a b : Fin d, a ≤ b → f a ≤ f b),
        ∏ r : Fin d, MvPolynomial.X (f r) := by
  unfold MvPolynomial.hsymm
  symm
  refine Finset.sum_bij
    (fun (f : Fin d → Fin m) _ => (⟨Multiset.ofList (List.ofFn f), by simp⟩ : Sym (Fin m) d))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) :=
      Multiset.coe_eq_coe.mp (congrArg Subtype.val hEq)
    exact List.ofFn_injective (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf₁).2 _ _ h.le)
      (List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf₂).2 _ _ h.le))
  · intro s _
    let l : List (Fin m) := s.val.sort (· ≤ ·)
    have hlen : l.length = d := by rw [Multiset.length_sort]; exact s.prop
    have hpw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort s.val (· ≤ ·)
    let f : Fin d → Fin m := fun i => l[i.val]'(hlen.symm ▸ i.isLt)
    have hofFn : List.ofFn f = l := List.ext_getElem (by rw [List.length_ofFn, hlen])
      fun i _ _ => by simp only [f, List.getElem_ofFn]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw a.val b.val _ _ hlt
    · apply Subtype.ext
      change Multiset.ofList (List.ofFn f) = s.val
      rw [hofFn]; exact Multiset.sort_eq s.val (· ≤ ·)
  · intro f _
    change (∏ r : Fin d, (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) =
      ((Multiset.ofList (List.ofFn f)).map MvPolynomial.X).prod
    have hmap : (List.ofFn f).map (MvPolynomial.X (R := R)) =
        List.ofFn (fun r : Fin d => (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
    rw [Multiset.map_coe, Multiset.prod_coe, hmap, List.prod_ofFn]

end PieriPrivate

public section

/-- M. Pieri's (1893) horizontal rule against Mathlib's `MvPolynomial.hsymm` over every
commutative ring `R`. -/
theorem pieri_horizontal_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurPoly R m lam * MvPolynomial.hsymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsHorizStrip lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition mu) := by
  rw [hsymm_eq_sum_monotone]
  refine schurPoly_mul_sum_eq_sum_strip R m true lam d _ List.ofFn
    (fun f => ∏ i : Fin d, (MvPolynomial.X (f i) : MvPolynomial (Fin m) R))
    (fun f hf => ?_)
    (fun _ _ _ _ h => List.ofFn_injective h)
    (fun l hl_len hl_pw => by
      let f : Fin d → Fin m := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
      have hofFn : List.ofFn f = l := List.ext_getElem (by rw [List.length_ofFn, hl_len])
        fun i _ _ => by simp only [f, List.getElem_ofFn]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, hofFn⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hl_pw a.val b.val _ _ hlt)
  refine ⟨List.length_ofFn,
    List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf).2 _ _ h.le, ?_⟩
  rw [MvPolynomial.prod_X_eq_monomial_count Finset.univ f]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
  ext a
  exact (List.count_ofFn f a).symm

/-- M. Pieri's (1893) vertical rule against Mathlib's `MvPolynomial.esymm` over every
commutative ring `R`. -/
theorem pieri_vertical_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurPoly R m lam * MvPolynomial.esymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsVertStrip lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition mu) := by
  unfold MvPolynomial.esymm
  refine schurPoly_mul_sum_eq_sum_strip R m false lam d _ (fun s => s.sort (· ≥ ·))
    (fun s => ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) R))
    (fun s hs => ?_)
    (fun s₁ _ s₂ _ h => Finset.ext fun a => by
      rw [← Finset.mem_sort (· ≥ ·), ← Finset.mem_sort (· ≥ ·), h])
    (fun l hl_len hl_pw =>
      ⟨l.toFinset,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,
            (List.toFinset_card_of_nodup hl_pw.sortedGT.nodup).trans hl_len⟩,
        hl_pw.sortedGT.sort_toFinset⟩)
  refine ⟨(Finset.length_sort (· ≥ ·)).trans (Finset.mem_powersetCard.mp hs).2,
    (Finset.sortedGT_sort s).pairwise, ?_⟩
  rw [MvPolynomial.prod_X_eq_monomial_indicator s]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
  ext a
  change (if a ∈ s then 1 else 0) = (s.sort (· ≥ ·)).count a
  rw [(Finset.sort_nodup s (· ≥ ·)).count]
  simp only [Finset.mem_sort]

/-! ### 3. Kostka (1882) dominance unitriangularity and the free `R`-module Schur basis -/

/-- Dominance partial order `mu ⊴ lam` (`mu` is dominated by `lam`) on Young diagrams of equal
cardinality. -/
@[expose] def DominatedBy (mu lam : YoungDiagram) : Prop :=
  mu.card = lam.card ∧
    ∀ k : ℕ, (∑ i ∈ Finset.range k, mu.rowLen i) ≤ ∑ i ∈ Finset.range k, lam.rowLen i

/-- C. Kostka's (1882) number `K_{λ, μ}` counting semistandard Young tableaux of shape `λ` and
content `μ`. -/
@[expose] def kostkaNum (lam mu : YoungDiagram) : ℕ :=
  ((boundedSSYTFinset lam (mu.colLen 0)).filter fun T =>
    ∀ a : Fin (mu.colLen 0),
      (lam.cells.filter fun c => T c.fst c.snd = a.val).card = mu.rowLen a.val).card

end

section KostkaAndBasisPrivate

private theorem kostkaNum_eq_card_finSSYT (lam mu : YoungDiagram) :
    kostkaNum lam mu =
      ((finSSYTFinset lam (mu.colLen 0)).filter fun T =>
        ∀ a : Fin (mu.colLen 0), finSSYTCount T a = mu.rowLen a.val).card := by
  unfold kostkaNum
  symm
  refine Finset.card_bij
    (fun T hT => finSSYTToTableau ⟨T, (Finset.mem_filter.mp hT).1⟩)
    ?_ ?_ ?_
  · intro T hT
    obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_filter.mpr
      ⟨(mem_boundedSSYTFinset_iff lam (mu.colLen 0) _).mpr fun c hc => by
          rw [finSSYTToTableau_apply_mem ⟨T, hmem⟩ hc]
          exact (T ⟨c, hc⟩).isLt,
       fun a => by
          rw [card_cells_finSSYTToTableau_eq ⟨T, hmem⟩ a.val a.isLt]
          exact hwt a⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    exact congrArg Subtype.val (finSSYTToTableau_injective hEq)
  · intro S hS
    obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hS
    have hlt := (mem_boundedSSYTFinset_iff lam (mu.colLen 0) S).mp hmem
    let U := tableauToFinSSYT S hlt
    refine ⟨U.val, Finset.mem_filter.mpr ⟨U.prop, fun a => ?_⟩,
      finSSYTToTableau_tableauToFinSSYT S hlt⟩
    rw [← card_cells_finSSYTToTableau_eq U a.val a.isLt, finSSYTToTableau_tableauToFinSSYT]
    exact hwt a

end KostkaAndBasisPrivate

public section

/-- Diagonal Kostka number: `K_{λ, λ} = 1`. -/
theorem kostkaNum_self (lam : YoungDiagram) : kostkaNum lam lam = 1 := by
  rw [kostkaNum_eq_card_finSSYT]
  obtain ⟨T₀, hT₀_val, hT₀_wt⟩ := canonical_finSSYT_exists (lam := lam) (m := lam.colLen 0) le_rfl
  rw [Finset.card_eq_one]
  refine ⟨T₀.val, Finset.ext fun T => ?_⟩
  rw [Finset.mem_singleton, Finset.mem_filter, mem_finSSYTFinset_iff]
  exact ⟨fun ⟨hT, hwt⟩ => funext fun c =>
      Fin.ext ((finSSYT_eq_canonical_of_weight hT hwt c).trans (hT₀_val c).symm),
    fun h => h ▸ ⟨(mem_finSSYTFinset_iff _).mp T₀.prop, hT₀_wt⟩⟩

/-- Kostka dominance triangularity: `K_{λ, μ} ≠ 0 → μ ⊴ λ`. -/
theorem dominatedBy_of_kostkaNum_ne_zero {lam mu : YoungDiagram} (h : kostkaNum lam mu ≠ 0) :
    DominatedBy mu lam := by
  rw [kostkaNum_eq_card_finSSYT] at h
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter, mem_finSSYTFinset_iff] at hT
  obtain ⟨hssyt, hwt⟩ := hT
  have hprefix : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, mu.rowLen i) ≤ ∑ i ∈ Finset.range k, lam.rowLen i := by
    intro k
    let S_lt := Finset.univ.filter fun c : YoungBox lam => (T c).val < k
    let S_row := Finset.univ.filter fun c : YoungBox lam => c.val.fst < k
    have hsub : S_lt ⊆ S_row := fun c hc => by
      simp only [S_lt, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact lt_of_le_of_lt (finSSYT_row_le_val hssyt c) hc
    have hcard_lt : S_lt.card = ∑ i ∈ Finset.range k, mu.rowLen i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := T)
        (t := Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k)
        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)]
      have hsum_fin : (∑ a ∈ Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k,
          (S_lt.filter fun c => T c = a).card) =
          ∑ a ∈ Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k, mu.rowLen a.val :=
        Finset.sum_congr rfl fun a ha => by
          have hfeq : (S_lt.filter fun c => T c = a) =
              Finset.univ.filter fun c : YoungBox lam => T c = a := by
            ext c
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp ha).2, h⟩⟩
          rw [hfeq]
          exact hwt a
      rw [hsum_fin]
      have hrange : (∑ a ∈ Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k,
          mu.rowLen a.val) =
          ∑ i ∈ Finset.range (min k (mu.colLen 0)), mu.rowLen i := by
        refine Finset.sum_bij (fun a _ => a.val)
          (fun a ha => Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp ha).2 a.isLt))
          (fun _ _ _ _ h => Fin.ext h)
          (fun i hi => by
            rw [Finset.mem_range, lt_min_iff] at hi
            exact ⟨⟨i, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hrange]
      refine Finset.sum_subset (Finset.range_mono (min_le_left k (mu.colLen 0))) fun i hi1 hi2 =>
        rowLen_eq_zero_of_colLen_le mu ?_
      rw [Finset.mem_range] at hi1 hi2
      omega
    have hcard_row : S_row.card = ∑ i ∈ Finset.range k, lam.rowLen i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c : YoungBox lam => c.val.fst)
        (t := Finset.range k) (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfeq : (S_row.filter fun c : YoungBox lam => c.val.fst = i) =
          Finset.univ.filter fun c : YoungBox lam => c.val.fst = i := by
        ext c
        simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.mp hi, h⟩⟩
      rw [hfeq, card_youngBox_row_eq]
    rw [← hcard_lt, ← hcard_row]
    exact Finset.card_le_card hsub
  refine ⟨?_, hprefix⟩
  have hcard_tot : lam.card = ∑ a : Fin (mu.colLen 0), finSSYTCount T a := by
    rw [YoungDiagram.card, ← Fintype.card_coe, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hmu_tot : mu.card = ∑ a : Fin (mu.colLen 0), mu.rowLen a.val := by
    rw [card_eq_sum_range_rowLen mu le_rfl]
    exact (Fin.sum_univ_eq_sum_range mu.rowLen (mu.colLen 0)).symm
  rw [hmu_tot, hcard_tot]
  exact Finset.sum_congr rfl fun a _ => (hwt a).symm

/-- Young diagrams with at most `m` rows (`lam.colLen 0 ≤ m`). -/
abbrev BoundedYoungDiagram (m : ℕ) : Type :=
  { lam : YoungDiagram // lam.colLen 0 ≤ m }

end

section SchurBasisPrivate

private instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun a b =>
  decidable_of_iff (a.rowLens = b.rowLens)
    ⟨fun h => ext_rowLen fun i => by rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, h],
      congrArg YoungDiagram.rowLens⟩

private def finsuppToBoundedDiagram {m : ℕ} (d : Fin m →₀ ℕ) : BoundedYoungDiagram m :=
  ⟨ofAntitone (Tuple.antitone_sortDesc fun j : Fin m => d j), colLen_ofAntitone_le _⟩

private noncomputable def boundedDiagramToFinsupp {m : ℕ} (lam : BoundedYoungDiagram m) :
    Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m => lam.val.rowLen i.val

private theorem finsuppToBoundedDiagram_rowLen {m : ℕ} (d : Fin m →₀ ℕ) (i : Fin m) :
    (finsuppToBoundedDiagram d).val.rowLen i.val =
      d (Tuple.sortDesc (fun j : Fin m => d j) i) :=
  rowLen_ofAntitone (Tuple.antitone_sortDesc fun j : Fin m => d j) i

private theorem finsuppToBoundedDiagram_boundedDiagramToFinsupp {m : ℕ}
    (lam : BoundedYoungDiagram m) :
    finsuppToBoundedDiagram (boundedDiagramToFinsupp lam) = lam := by
  apply Subtype.ext; apply ext_rowLen; intro i
  by_cases hi : i < m
  · rw [finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩]
    have hanti : Antitone (fun j : Fin m => (boundedDiagramToFinsupp lam) j) :=
      fun _ _ hab => lam.val.rowLen_anti _ _ hab
    have heq := congrFun (Tuple.unique_antitone
      (f := fun j : Fin m => (boundedDiagramToFinsupp lam) j)
      (σ := Tuple.sortDesc (fun j : Fin m => (boundedDiagramToFinsupp lam) j)) (τ := 1)
      (Tuple.antitone_sortDesc _) hanti) ⟨i, hi⟩
    exact heq
  · rw [rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi)),
      rowLen_eq_zero_of_colLen_le _ (le_trans lam.prop (not_lt.mp hi))]

private theorem finsuppToBoundedDiagram_equivMapDomain {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m →₀ ℕ) :
    finsuppToBoundedDiagram (d.equivMapDomain σ) = finsuppToBoundedDiagram d := by
  apply Subtype.ext; apply ext_rowLen; intro i
  by_cases hi : i < m
  · rw [finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩, finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩]
    have hfun : (fun j : Fin m => (d.equivMapDomain σ) j) = (fun j => d j) ∘ σ.symm :=
      funext fun j => Finsupp.equivMapDomain_apply σ d j
    have h1 := congrFun (Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
      (f := fun j => d j) (σ := σ.symm)) ⟨i, hi⟩
    dsimp only [Function.comp_apply] at h1
    rw [← h1, congrArg Tuple.sortDesc hfun]
    exact Finsupp.equivMapDomain_apply σ d _
  · rw [rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi)),
      rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi))]

private theorem exists_perm_equivMapDomain_of_diagram_eq {m : ℕ} (d : Fin m →₀ ℕ) :
    ∃ σ : Equiv.Perm (Fin m),
      (boundedDiagramToFinsupp (finsuppToBoundedDiagram d)).equivMapDomain σ = d := by
  let τ := Tuple.sortDesc (fun j : Fin m => d j)
  refine ⟨τ, ?_⟩
  ext j
  rw [Finsupp.equivMapDomain_apply]
  change (finsuppToBoundedDiagram d).val.rowLen (τ.symm j).val = d j
  rw [finsuppToBoundedDiagram_rowLen]
  simp only [τ, Equiv.apply_symm_apply]

private theorem finsuppToBoundedDiagram_card {m : ℕ} (d : Fin m →₀ ℕ) :
    (finsuppToBoundedDiagram d).val.card = ∑ i : Fin m, d i := by
  rw [card_eq_sum_range_rowLen _ (finsuppToBoundedDiagram d).prop, ← Fin.sum_univ_eq_sum_range]
  have h1 : (∑ i : Fin m, (finsuppToBoundedDiagram d).val.rowLen i.val) =
      ∑ i : Fin m, d (Tuple.sortDesc (fun j : Fin m => d j) i) :=
    Finset.sum_congr rfl fun i _ => finsuppToBoundedDiagram_rowLen d i
  rw [h1]
  exact Equiv.sum_comp (Tuple.sortDesc (fun j : Fin m => d j)) fun j => d j

private noncomputable def monomOrbit {m : ℕ} (lam : BoundedYoungDiagram m) :
    Finset (Fin m →₀ ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) => (boundedDiagramToFinsupp lam).equivMapDomain σ

private theorem mem_monomOrbit_iff {m : ℕ} (lam : BoundedYoungDiagram m) (d : Fin m →₀ ℕ) :
    d ∈ monomOrbit lam ↔ finsuppToBoundedDiagram d = lam := by
  simp only [monomOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [finsuppToBoundedDiagram_equivMapDomain, finsuppToBoundedDiagram_boundedDiagramToFinsupp]
  · rintro rfl
    exact exists_perm_equivMapDomain_of_diagram_eq d

private noncomputable def monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) : MvPolynomial (Fin m) R :=
  ∑ d ∈ monomOrbit lam, MvPolynomial.monomial d (1 : R)

private theorem coeff_monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) (d : Fin m →₀ ℕ) :
    (monomSymmPoly R m lam).coeff d =
      if finsuppToBoundedDiagram d = lam then 1 else 0 := by
  unfold monomSymmPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hd : finsuppToBoundedDiagram d = lam
  · have hdmem : d ∈ monomOrbit lam := (mem_monomOrbit_iff lam d).mpr hd
    simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single d]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
    · intro e _ hne; simp only [MvPolynomial.coeff_monomial, Ne.symm hne, ↓reduceIte]
    · intro hnot; exact absurd hdmem hnot
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e ≠ d := fun hEq => hd (hEq ▸ (mem_monomOrbit_iff lam e).mp he)
    simp only [MvPolynomial.coeff_monomial, Ne.symm hne, ↓reduceIte]

private theorem isSymmetric_monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (monomSymmPoly R m lam).IsSymmetric := by
  intro σ
  unfold monomSymmPoly
  rw [map_sum]
  refine Finset.sum_equiv
    { toFun := fun d => d.equivMapDomain σ
      invFun := fun d => d.equivMapDomain σ.symm
      left_inv := fun d => by
        ext j; simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      right_inv := fun d => by
        ext j; simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply] }
    (fun d => by
      simp only [Equiv.coe_fn_mk, mem_monomOrbit_iff, finsuppToBoundedDiagram_equivMapDomain])
    fun d _ => by
      rw [MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]; rfl

private theorem symm_eq_sum_monomSymmPoly {R : Type u} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} (hf : f.IsSymmetric) :
    f = ∑ lam ∈ f.support.image finsuppToBoundedDiagram,
      f.coeff (boundedDiagramToFinsupp lam) • monomSymmPoly R m lam := by
  ext d
  rw [MvPolynomial.coeff_sum]
  let lam₀ := finsuppToBoundedDiagram d
  have hcoeff_eq : f.coeff (boundedDiagramToFinsupp lam₀) = f.coeff d := by
    obtain ⟨σ, hσ⟩ := exists_perm_equivMapDomain_of_diagram_eq d
    have h1 := MvPolynomial.coeff_rename_mapDomain σ σ.injective f (boundedDiagramToFinsupp lam₀)
    rw [← Finsupp.equivMapDomain_eq_mapDomain, hσ, hf σ] at h1
    exact h1.symm
  by_cases hmem : lam₀ ∈ f.support.image finsuppToBoundedDiagram
  · rw [Finset.sum_eq_single lam₀]
    · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomSymmPoly]
      simp only [lam₀, ↓reduceIte, smul_eq_mul, mul_one]
      exact hcoeff_eq.symm
    · intro lam _ hne
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomSymmPoly]
      simp only [lam₀, Ne.symm hne, ↓reduceIte, smul_zero]
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff d = 0 := by
      by_contra hnz
      exact hmem (Finset.mem_image_of_mem finsuppToBoundedDiagram
        (MvPolynomial.mem_support_iff.mpr hnz))
    rw [hzero]; symm
    refine Finset.sum_eq_zero fun lam hlam => ?_
    have hne : lam₀ ≠ lam := fun hEq => hmem (hEq ▸ hlam)
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomSymmPoly]
    simp only [lam₀, hne, ↓reduceIte, smul_zero]

private theorem coeff_schurPoly_eq_kostka (R : Type u) [CommRing R] (m : ℕ)
    (lam mu : BoundedYoungDiagram m) :
    (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) =
      (kostkaNum lam.val mu.val : R) := by
  rw [schurPoly_eq_sum_monomial, MvPolynomial.coeff_sum, kostkaNum_eq_card_finSSYT]
  have h1 : (∑ T : FinSSYT lam.val m,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T.val)) (1 : R)).coeff
        (boundedDiagramToFinsupp mu)) =
      ((Finset.univ.filter fun T : FinSSYT lam.val m =>
        ∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm (finSSYTCount T.val) = boundedDiagramToFinsupp mu ↔
        ∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val :=
      ⟨fun h a => congrArg (fun d : Fin m →₀ ℕ => d a) h, fun h => Finsupp.ext h⟩
    split_ifs with h1 h2 h2
    · exact Nat.cast_one.symm
    · exact absurd (hiff.mp h1.symm) h2
    · exact absurd (hiff.mpr h2).symm h1
    · exact Nat.cast_zero.symm
  rw [h1]
  congr 1
  have hlt_col : ∀ (T : FinSSYT lam.val m)
      (_ : T ∈ Finset.univ.filter fun T : FinSSYT lam.val m =>
        ∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val)
      (c : YoungBox lam.val), (T.val c).val < mu.val.colLen 0 := fun T hT c => by
    have hwt := (Finset.mem_filter.mp hT).2
    by_contra hge
    have h0 : finSSYTCount T.val (T.val c) = 0 :=
      (hwt (T.val c)).trans (rowLen_eq_zero_of_colLen_le mu.val (not_lt.mp hge))
    have hpos : 0 < finSSYTCount T.val (T.val c) :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  refine Finset.card_bij
    (fun T hT => fun c => ⟨(T.val c).val, hlt_col T hT c⟩)
    ?_ ?_ ?_
  · intro T hT
    have hwt := (Finset.mem_filter.mp hT).2
    have hssyt := (mem_finSSYTFinset_iff _).mp T.prop
    refine Finset.mem_filter.mpr ⟨(mem_finSSYTFinset_iff _).mpr
      ⟨fun a b hr hc => hssyt.1 a b hr hc, fun a b hr hc => hssyt.2 a b hr hc⟩, fun a => ?_⟩
    let a' : Fin m := ⟨a.val, lt_of_lt_of_le a.isLt mu.prop⟩
    have hEq_filt :
        finSSYTCount (fun c => (⟨(T.val c).val, hlt_col T hT c⟩ : Fin (mu.val.colLen 0))) a =
        finSSYTCount T.val a' := by
      unfold finSSYTCount
      congr 1
    rw [hEq_filt]
    exact hwt a'
  · intro T₁ _ T₂ _ hEq
    apply Subtype.ext
    funext c
    exact Fin.ext (congrArg (fun x : Fin (mu.val.colLen 0) => x.val) (congrFun hEq c))
  · intro U hU
    rw [Finset.mem_filter, mem_finSSYTFinset_iff] at hU
    let T_fn : YoungBox lam.val → Fin m := fun c => ⟨(U c).val, lt_of_lt_of_le (U c).isLt mu.prop⟩
    have hT_ssyt : IsFinSSYT T_fn :=
      ⟨fun a b hr hc => hU.1.1 a b hr hc, fun a b hr hc => hU.1.2 a b hr hc⟩
    refine ⟨⟨T_fn, (mem_finSSYTFinset_iff _).mpr hT_ssyt⟩, ?_, funext fun _ => Fin.ext rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    by_cases ha : a.val < mu.val.colLen 0
    · have hEq_filt : finSSYTCount T_fn a = finSSYTCount U ⟨a.val, ha⟩ := by
        unfold finSSYTCount
        congr 1
      rw [hEq_filt]
      exact hU.2 ⟨a.val, ha⟩
    · rw [rowLen_eq_zero_of_colLen_le mu.val (not_lt.mp ha), finSSYTCount, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro c _ hEq
      have hlt := (U c).isLt
      have hval := congrArg Fin.val hEq
      dsimp only [T_fn] at hval
      omega

private theorem rowLens_lt_of_dominatedBy_ne {mu lam : YoungDiagram}
    (hdom : DominatedBy mu lam) (hne : mu ≠ lam) :
    mu.rowLens < lam.rowLens := by
  change List.Lex (· < ·) mu.rowLens lam.rowLens
  have hex : ∃ i, mu.rowLen i ≠ lam.rowLen i := by
    by_contra hno
    push Not at hno
    exact hne (ext_rowLen hno)
  let k := Nat.find hex
  have hk_ne : mu.rowLen k ≠ lam.rowLen k := Nat.find_spec hex
  have hk_eq : ∀ i < k, mu.rowLen i = lam.rowLen i := fun i hi => by
    have hmin := Nat.find_min hex hi
    push Not at hmin
    exact hmin
  have hsum_eq : (∑ i ∈ Finset.range k, mu.rowLen i) = ∑ i ∈ Finset.range k, lam.rowLen i :=
    Finset.sum_congr rfl fun i hi => hk_eq i (Finset.mem_range.mp hi)
  have hsum_le := hdom.2 (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq] at hsum_le
  have hk_lt : mu.rowLen k < lam.rowLen k := by omega
  have hk_lam : k < lam.rowLens.length := by
    rw [YoungDiagram.length_rowLens]
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hk_mu_le : k ≤ mu.rowLens.length := by
    by_contra hgt
    have hi : mu.rowLens.length < k := not_le.mp hgt
    have h0 : mu.rowLen mu.rowLens.length = 0 :=
      rowLen_eq_zero_of_colLen_le mu (by rw [YoungDiagram.length_rowLens])
    have hpos : 0 < lam.rowLen mu.rowLens.length :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by rw [← YoungDiagram.length_rowLens]; exact lt_trans hi hk_lam))
    have := hk_eq mu.rowLens.length hi
    omega
  have htake : mu.rowLens.take k = lam.rowLens.take k := by
    refine List.ext_getElem
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hk_mu_le,
        Nat.min_eq_left hk_lam.le]) fun i h1 h2 => ?_
    simp only [List.getElem_take, YoungDiagram.get_rowLens]
    exact hk_eq i (by simp only [List.length_take, Nat.min_eq_left hk_mu_le] at h1; exact h1)
  rw [← List.take_append_drop k mu.rowLens, ← List.take_append_drop k lam.rowLens, htake]
  refine List.Lex.append_left (· < ·) ?_ _
  rw [List.drop_eq_getElem_cons hk_lam]
  by_cases hk_mu : k < mu.rowLens.length
  · rw [List.drop_eq_getElem_cons hk_mu]
    exact List.Lex.rel (by simpa only [YoungDiagram.get_rowLens] using hk_lt)
  · rw [List.drop_eq_nil_of_le (not_lt.mp hk_mu)]
    exact List.Lex.nil

private def boundedDiagramsOfCard (m d : ℕ) : Finset (BoundedYoungDiagram m) :=
  let F := (youngDiagramsOfCard d).filter fun x : YoungDiagram => x.colLen 0 ≤ m
  F.attach.map
    ({ toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.prop).2⟩
       inj' := fun _ _ h =>
         Subtype.ext (congrArg (fun z : BoundedYoungDiagram m => z.val) h) } :
      { y : YoungDiagram // y ∈ F } ↪ BoundedYoungDiagram m)

private theorem mem_boundedDiagramsOfCard_iff {m d : ℕ} (mu : BoundedYoungDiagram m) :
    mu ∈ boundedDiagramsOfCard m d ↔ mu.val.card = d := by
  unfold boundedDiagramsOfCard
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, _⟩, hEq⟩
    have hxval : x = mu.val := congrArg (fun z : BoundedYoungDiagram m => z.val) hEq
    rw [← hxval]; exact mem_youngDiagramsOfCard_iff.mp hx
  · intro hcard
    exact ⟨mu.val, ⟨mem_youngDiagramsOfCard_iff.mpr hcard, mu.prop⟩, Subtype.ext rfl⟩

private theorem schurPoly_support_image_subset (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (schurPoly R m lam.val).support.image finsuppToBoundedDiagram ⊆
      boundedDiagramsOfCard m lam.val.card := by
  intro mu hmu
  simp only [Finset.mem_image, MvPolynomial.mem_support_iff] at hmu
  obtain ⟨d, hd, rfl⟩ := hmu
  rw [mem_boundedDiagramsOfCard_iff, finsuppToBoundedDiagram_card]
  obtain ⟨T, hTnz⟩ : ∃ T : FinSSYT lam.val m,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T.val)) (1 : R)).coeff d ≠
        0 := by
    by_contra hno; push Not at hno; apply hd
    rw [schurPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun T _ => hno T
  rw [MvPolynomial.coeff_monomial] at hTnz
  split_ifs at hTnz with hEq
  · rw [hEq]
    change ∑ i : Fin m, finSSYTCount T.val i = lam.val.card
    rw [YoungDiagram.card, ← Fintype.card_coe, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := T.val) fun _ _ => Finset.mem_univ _).symm
  · exact absurd rfl hTnz

private theorem schurPoly_eq_monom_plus_lower (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    schurPoly R m lam.val =
      monomSymmPoly R m lam +
        ∑ mu ∈ (boundedDiagramsOfCard m lam.val.card).filter
            (fun mu => mu.val.rowLens < lam.val.rowLens),
          (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
  let S := boundedDiagramsOfCard m lam.val.card
  have hexp := symm_eq_sum_monomSymmPoly (isSymmetric_schurPoly R m lam.val)
  have hsupp_sub := schurPoly_support_image_subset R m lam
  have hexpS : schurPoly R m lam.val =
      ∑ mu ∈ S, (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
    rw [hexp]
    have hsum_eq : (∑ mu ∈ (schurPoly R m lam.val).support.image finsuppToBoundedDiagram,
        (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) • monomSymmPoly R m mu) =
        ∑ mu ∈ S,
          (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) • monomSymmPoly R m mu := by
      refine Finset.sum_subset hsupp_sub fun mu _ hnot => ?_
      have hzero : (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) = 0 := by
        by_contra hnz
        have himg := Finset.mem_image_of_mem finsuppToBoundedDiagram
          (MvPolynomial.mem_support_iff.mpr hnz)
        rw [finsuppToBoundedDiagram_boundedDiagramToFinsupp] at himg
        exact hnot himg
      rw [hzero, zero_smul]
    rw [hsum_eq]
    exact Finset.sum_congr rfl fun mu _ => by rw [coeff_schurPoly_eq_kostka]
  rw [hexpS]
  have hlam_mem : lam ∈ S := (mem_boundedDiagramsOfCard_iff lam).mpr rfl
  rw [← Finset.add_sum_erase S _ hlam_mem, kostkaNum_self, Nat.cast_one, one_smul]
  congr 1
  have hsub_filt : S.filter (fun mu => mu.val.rowLens < lam.val.rowLens) ⊆ S.erase lam := by
    intro mu hmu
    simp only [Finset.mem_filter, Finset.mem_erase] at hmu ⊢
    exact ⟨fun hEq => lt_irrefl _ (hEq ▸ hmu.2), hmu.1⟩
  refine (Finset.sum_subset hsub_filt fun mu hmu hnot => ?_).symm
  rw [Finset.mem_erase] at hmu
  simp only [Finset.mem_filter] at hnot
  have hkn0 : kostkaNum lam.val mu.val = 0 := by
    by_contra hnz
    exact hnot ⟨hmu.2, rowLens_lt_of_dominatedBy_ne (dominatedBy_of_kostkaNum_ne_zero hnz)
      (fun h => hmu.1 (Subtype.ext h))⟩
  rw [hkn0, Nat.cast_zero, zero_smul]

private theorem schur_linearIndependent (R : Type u) [CommRing R] (m : ℕ) :
    LinearIndependent R
      (fun lam : BoundedYoungDiagram m =>
        (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum lam hlam
  by_contra hnz
  let snz := s.filter fun x => c x ≠ 0
  obtain ⟨u, hu_filt, hmax_u⟩ := Finset.exists_max_image snz
    (fun x : BoundedYoungDiagram m => toLex (x.val.card, x.val.rowLens))
    ⟨lam, Finset.mem_filter.mpr ⟨hlam, hnz⟩⟩
  obtain ⟨hu_mem, hu_nz⟩ := Finset.mem_filter.mp hu_filt
  have hval_zero : (∑ x ∈ s, c x • schurPoly R m x.val) = 0 := by
    have h1 := congrArg (MvPolynomial.symmetricSubalgebra (Fin m) R).val hsum
    simpa only [map_sum, map_smul, map_zero, Subalgebra.coe_val] using h1
  have hcoeff :=
    congrArg (fun p : MvPolynomial (Fin m) R => p.coeff (boundedDiagramToFinsupp u)) hval_zero
  rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_sum] at hcoeff
  have hsingle :
      (∑ x ∈ s, (c x • schurPoly R m x.val).coeff (boundedDiagramToFinsupp u)) = c u := by
    rw [Finset.sum_eq_single u]
    · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_schurPoly_eq_kostka,
        kostkaNum_self, Nat.cast_one, smul_eq_mul, mul_one]
    · intro v hv hvu
      by_cases hcv : c v = 0
      · rw [hcv, zero_smul, AddMonoidAlgebra.coeff_zero, zero_apply]
      · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_schurPoly_eq_kostka]
        have hkn0 : kostkaNum v.val u.val = 0 := by
          by_contra hkn
          have hdom := dominatedBy_of_kostkaNum_ne_zero hkn
          have hlex' := rowLens_lt_of_dominatedBy_ne hdom (fun h => hvu (Subtype.ext h.symm))
          have hle := hmax_u v (Finset.mem_filter.mpr ⟨hv, hcv⟩)
          have hlt : toLex (u.val.card, u.val.rowLens) < toLex (v.val.card, v.val.rowLens) := by
            rw [hdom.1]
            exact Prod.Lex.right _ hlex'
          exact not_lt_of_ge hle hlt
        rw [hkn0, Nat.cast_zero, smul_zero]
    · intro hnot
      exact absurd hu_mem hnot
  rw [hsingle] at hcoeff
  exact hu_nz hcoeff

private theorem schur_span_top (R : Type u) [CommRing R] (m : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun lam : BoundedYoungDiagram m =>
      (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) R)) := by
  classical
  let spanSchur := Submodule.span R (Set.range fun lam : BoundedYoungDiagram m =>
    (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
      MvPolynomial.symmetricSubalgebra (Fin m) R))
  have hmonom_mem : ∀ (d : ℕ) (lam : BoundedYoungDiagram m), lam.val.card = d →
      (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) R) ∈ spanSchur := by
    intro d
    let S : Finset (BoundedYoungDiagram m) := boundedDiagramsOfCard m d
    suffices hrank : ∀ r (lam : BoundedYoungDiagram m), lam.val.card = d →
        (S.filter fun mu : BoundedYoungDiagram m => mu.val.rowLens < lam.val.rowLens).card = r →
        (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R) ∈ spanSchur by
      intro lam hsz
      exact hrank _ lam hsz rfl
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro lam hsz hcard
      have hexp := schurPoly_eq_monom_plus_lower R m lam
      rw [hsz] at hexp
      let schurEl : MvPolynomial.symmetricSubalgebra (Fin m) R :=
        ⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩
      let lowerSum : MvPolynomial.symmetricSubalgebra (Fin m) R :=
        ∑ mu ∈ S.filter (fun mu => mu.val.rowLens < lam.val.rowLens),
          (kostkaNum lam.val mu.val : R) •
            (⟨monomSymmPoly R m mu, isSymmetric_monomSymmPoly R m mu⟩ :
              MvPolynomial.symmetricSubalgebra (Fin m) R)
      have hEq_sub : (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R) = schurEl - lowerSum := by
        apply Subtype.ext
        change monomSymmPoly R m lam =
          (MvPolynomial.symmetricSubalgebra (Fin m) R).val (schurEl - lowerSum)
        simp only [map_sub, map_sum, map_smul, schurEl, lowerSum, Subalgebra.coe_val]
        rw [hexp, add_sub_cancel_right]
      rw [hEq_sub]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨lam, rfl⟩) ?_
      refine Submodule.sum_mem _ fun mu hmu => Submodule.smul_mem _ _ ?_
      simp only [Finset.mem_filter] at hmu
      have hsub_lt : S.filter (fun nu => nu.val.rowLens < mu.val.rowLens) ⊂
          S.filter (fun nu => nu.val.rowLens < lam.val.rowLens) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨mu, Finset.mem_filter.mpr hmu, fun h =>
            lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro nu hnu
          simp only [Finset.mem_filter] at hnu ⊢
          exact ⟨hnu.1, lt_trans hnu.2 hmu.2⟩
      exact ih _ (hcard ▸ Finset.card_lt_card hsub_lt) mu
        ((mem_boundedDiagramsOfCard_iff mu).mp hmu.1) rfl
  intro f _
  have hexp : f = ∑ lam ∈ f.val.support.image finsuppToBoundedDiagram,
      f.val.coeff (boundedDiagramToFinsupp lam) •
        (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R) := by
    apply Subtype.ext
    change f.val = (MvPolynomial.symmetricSubalgebra (Fin m) R).val _
    simp only [map_sum, map_smul, Subalgebra.coe_val]
    exact symm_eq_sum_monomSymmPoly f.prop
  rw [hexp]
  exact Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (hmonom_mem _ lam rfl)

end SchurBasisPrivate

public section

/-- Free `R`-module Schur basis `{s_λ : ℓ(λ) ≤ m}` of `MvPolynomial.symmetricSubalgebra (Fin m) R`
over every commutative ring `R` (including `ℤ`, `ZMod 1`, `ZMod 2`, `ZMod 4`, and `m = 0`). -/
noncomputable def schurBasisSymmetricSubalgebra (R : Type u) [CommRing R] (m : ℕ) :
    Module.Basis (BoundedYoungDiagram m) R (MvPolynomial.symmetricSubalgebra (Fin m) R) :=
  Module.Basis.mk (schur_linearIndependent R m) (schur_span_top R m)

/-- Evaluation formula for `schurBasisSymmetricSubalgebra`. -/
theorem schurBasisSymmetricSubalgebra_apply (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (schurBasisSymmetricSubalgebra R m lam).val = schurPoly R m lam.val := by
  unfold schurBasisSymmetricSubalgebra
  rw [Module.Basis.mk_apply]

end

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
