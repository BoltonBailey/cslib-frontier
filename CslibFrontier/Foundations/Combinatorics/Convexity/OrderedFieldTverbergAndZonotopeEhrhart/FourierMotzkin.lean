/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Computable Rational Fourier–Motzkin Engine and Zonotope Fiber Intervals

Purely algebraic, zero-`Real` (`assert_not_exists Real`) formalization of a computable rational
Fourier–Motzkin elimination engine (`FMConstraint`, `fmElimLast`, `fmFeasible`) and its
application to closed and relative-interior lattice points of integer zonotopes `t · Z(V) ⊂ ℚ^d`:

1. **Zonotope membership & computable lattice-point enumerators:** `InZonotope`, `InZonotopeRelInt`,
   computable Fourier–Motzkin decidability instances (`zonotopeFMFeasible`,
   `zonotopeFMFeasible_eq_true_iff`), and computable finite sets `zonotopeLatticePts` and
   `zonotopeRelIntLatticePts` with exact membership characterization (`mem_zonotopeLatticePts_iff`).
2. **Fiber interval projection:** multi-variable Fourier–Motzkin elimination (`fmElimMany`) proves
   that every projected zonotope fiber over `x' ∈ ℤ^{d'}` is an exact rational interval `[a, b]`
   (closed case) or `(a, b)` (non-coloop relative-interior case).

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.InZonotope`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InZonotopeRelInt`: closed and strict open-coefficient
  (relative-interior for `1 ≤ t`) membership in the `t`-dilated integer zonotope `t · Z(V) ⊂ ℚ^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.FMConstraint`,
  `Cslib.Combinatorics.OrderedFieldConvexity.fmElimLast`,
  `Cslib.Combinatorics.OrderedFieldConvexity.fmFeasible`: computable rational Fourier–Motzkin
  inequality constraints and feasibility decision procedure.
* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeConstraints`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeLatticePts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeRelIntLatticePts`: computable Fourier–Motzkin
  zonotope membership test and lattice-point enumerators.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible_eq_true_iff`: soundness and
  completeness of computable Fourier–Motzkin decidability for `InZonotope` and `InZonotopeRelInt`.
* `Cslib.Combinatorics.OrderedFieldConvexity.mem_zonotopeLatticePts_iff`: exact membership
  characterization for `zonotopeLatticePts` and `zonotopeRelIntLatticePts`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_zonotope_fiber_closed_bounds`,
  `Cslib.Combinatorics.OrderedFieldConvexity.exists_zonotope_fiber_open_bounds_noncoloop`: exact
  rational interval characterizations of 1D zonotope fibers.

## Implementation notes

A Boolean-indexed inequality relation `fmRel` unifies strict (`<`) and nonstrict (`≤`) constraint
algebra across single-variable elimination, 1D interval extraction, and zonotope fiber projections.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Closed and Relative-Interior Zonotope Membership -/

/-- Membership in the closed `t`-dilated zonotope `t · Z(V) ⊂ ℚ^d`. -/
@[expose] def InZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-- Strict open-coefficient zonotope membership `∃ lam, (∀ i, 0 < lam i ∧ lam i < t) ∧ ...`
matching the relative interior `(t · Z(V))° ⊂ ℚ^d` when `1 ≤ t` (at `t = 0`, this holds iff
`m = 0 ∧ z = 0`). -/
@[expose] def InZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 < lam i ∧ lam i < (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-! ### Computable Rational Fourier–Motzkin Decision Engine -/

/-- A rational linear inequality `∑ i, coeff i * x i ≤ rhs` (or `< rhs` when `strict = true`). -/
structure FMConstraint (n : ℕ) where
  /-- Rational coefficient vector. -/
  coeff : Fin n → ℚ
  /-- Rational right-hand side. -/
  rhs : ℚ
  /-- Whether the inequality is strict (`<`) rather than nonstrict (`≤`). -/
  strict : Bool

/-- Unified strict (`<`) / nonstrict (`≤`) rational comparison indexed by `strict : Bool`. -/
private def fmRel (strict : Bool) (a b : ℚ) : Prop :=
  if strict then a < b else a ≤ b

private def FMConstraint.holds {n : ℕ} (c : FMConstraint n) (x : Fin n → ℚ) : Prop :=
  fmRel c.strict (∑ i : Fin n, c.coeff i * x i) c.rhs

private def fmSat {n : ℕ} (cs : List (FMConstraint n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ cs, c.holds x

/-- Single-variable Fourier–Motzkin elimination of the last coordinate `Fin.last n`. -/
@[expose] def fmElimLast {n : ℕ} (cs : List (FMConstraint (n + 1))) : List (FMConstraint n) :=
  let zeros := cs.filterMap fun c =>
    if c.coeff (Fin.last n) = 0 then
      some ⟨fun i => c.coeff i.castSucc, c.rhs, c.strict⟩
    else none
  let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
  let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
  let pairs := neg.flatMap fun l =>
    pos.map fun u =>
      let a := -l.coeff (Fin.last n)
      let b := u.coeff (Fin.last n)
      ⟨fun i => a * u.coeff i.castSucc + b * l.coeff i.castSucc,
        a * u.rhs + b * l.rhs, l.strict || u.strict⟩
  zeros ++ pairs

/-- Computable Fourier–Motzkin feasibility test for a finite system of rational linear
inequalities. -/
@[expose] def fmFeasible : ∀ {n : ℕ}, List (FMConstraint n) → Bool
  | 0, cs => cs.all fun c => if c.strict then decide (0 < c.rhs) else decide (0 ≤ c.rhs)
  | _ + 1, cs => fmFeasible (fmElimLast cs)

section FourierMotzkinCore

@[local simp] private theorem fmRel_false (a b : ℚ) : fmRel false a b ↔ a ≤ b := Iff.rfl

@[local simp] private theorem fmRel_true (a b : ℚ) : fmRel true a b ↔ a < b := Iff.rfl

private theorem fmRel_le {s : Bool} {a b : ℚ} (h : fmRel s a b) : a ≤ b := by
  cases s with
  | false => exact h
  | true => exact h.le

private theorem fmRel_of_lt {s : Bool} {a b : ℚ} (h : a < b) : fmRel s a b := by
  cases s with
  | false => exact h.le
  | true => exact h

private theorem fmRel_trans_le {s : Bool} {a b c : ℚ} (h₁ : fmRel s a b) (h₂ : b ≤ c) :
    fmRel s a c := by
  cases s with
  | false => exact le_trans h₁ h₂
  | true => exact lt_of_lt_of_le h₁ h₂

private theorem fmRel_le_trans {s : Bool} {a b c : ℚ} (h₁ : a ≤ b) (h₂ : fmRel s b c) :
    fmRel s a c := by
  cases s with
  | false => exact le_trans h₁ h₂
  | true => exact lt_of_le_of_lt h₁ h₂

private theorem fmRel_mul_pos_add {s₁ s₂ : Bool} {a b x₁ y₁ x₂ y₂ : ℚ}
    (ha : 0 < a) (hb : 0 < b) (h₁ : fmRel s₁ x₁ y₁) (h₂ : fmRel s₂ x₂ y₂) :
    fmRel (s₁ || s₂) (a * x₁ + b * x₂) (a * y₁ + b * y₂) := by
  cases s₁ <;> cases s₂ <;> simp only [fmRel, Bool.false_or, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte] at h₁ h₂ ⊢
  · exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le) (mul_le_mul_of_nonneg_left h₂ hb.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
      (mul_lt_mul_of_pos_left h₂ hb)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le)
  · exact add_lt_add (mul_lt_mul_of_pos_left h₁ ha) (mul_lt_mul_of_pos_left h₂ hb)

private theorem fmRel_div_iff_of_pos {s : Bool} {a b c : ℚ} (hc : 0 < c) :
    fmRel s (a / c) b ↔ fmRel s a (b * c) := by
  cases s <;> simp [fmRel, div_le_iff₀ hc, div_lt_iff₀ hc]

private theorem fmRel_le_div_iff_of_pos {s : Bool} {a b c : ℚ} (hc : 0 < c) :
    fmRel s a (b / c) ↔ fmRel s (a * c) b := by
  cases s <;> simp [fmRel, le_div_iff₀ hc, lt_div_iff₀ hc]

private theorem fmRel_div_div_iff {s : Bool} {x y a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    fmRel s (x / a) (y / b) ↔ fmRel s (x * b) (y * a) := by
  cases s <;> simp [fmRel, div_le_div_iff₀ ha hb, div_lt_div_iff₀ ha hb]

private theorem fmRel_div_iff_of_neg {s : Bool} {a b c : ℚ} (hc : c < 0) :
    fmRel s (a / c) b ↔ fmRel s (b * c) a := by
  cases s <;> simp [fmRel, div_le_iff_of_neg hc, div_lt_iff_of_neg hc]

private theorem FMConstraint.holds_nonstrict_iff {n : ℕ} (coeff : Fin n → ℚ)
    (rhs : ℚ) (x : Fin n → ℚ) :
    FMConstraint.holds ⟨coeff, rhs, false⟩ x ↔ (∑ i : Fin n, coeff i * x i) ≤ rhs :=
  Iff.rfl

private theorem FMConstraint.holds_neg_unit {n : ℕ} (i : Fin n) (strict : Bool)
    (x : Fin n → ℚ) :
    FMConstraint.holds ⟨fun k => if k = i then -1 else 0, 0, strict⟩ x ↔ fmRel strict 0 (x i) := by
  cases strict <;> simp [FMConstraint.holds, fmRel]

private theorem FMConstraint.holds_pos_unit {n : ℕ} (i : Fin n) (rhs : ℚ)
    (strict : Bool) (x : Fin n → ℚ) :
    FMConstraint.holds ⟨fun k => if k = i then 1 else 0, rhs, strict⟩ x ↔
      fmRel strict (x i) rhs := by
  cases strict <;> simp [FMConstraint.holds, fmRel]

private theorem mem_fmElimLast_iff {n : ℕ} {cs : List (FMConstraint (n + 1))} {c : FMConstraint n} :
    c ∈ fmElimLast cs ↔
      (∃ c₀ ∈ cs, c₀.coeff (Fin.last n) = 0 ∧
        c = ⟨fun i => c₀.coeff i.castSucc, c₀.rhs, c₀.strict⟩) ∨
      (∃ l ∈ cs, l.coeff (Fin.last n) < 0 ∧
        ∃ u ∈ cs, 0 < u.coeff (Fin.last n) ∧
          c = ⟨fun i => (-l.coeff (Fin.last n)) * u.coeff i.castSucc +
              u.coeff (Fin.last n) * l.coeff i.castSucc,
            (-l.coeff (Fin.last n)) * u.rhs + u.coeff (Fin.last n) * l.rhs,
            l.strict || u.strict⟩) := by
  unfold fmElimLast
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨c₀, hc₀, hmatch⟩ | ⟨l, ⟨hl, hl_neg⟩, u, ⟨hu, hu_pos⟩, rfl⟩)
    · split_ifs at hmatch with h0
      cases hmatch
      exact Or.inl ⟨c₀, hc₀, h0, rfl⟩
    · exact Or.inr ⟨l, hl, hl_neg, u, hu, hu_pos, rfl⟩
  · rintro (⟨c₀, hc₀, h0, rfl⟩ | ⟨l, hl, hl_neg, u, hu, hu_pos, rfl⟩)
    · exact Or.inl ⟨c₀, hc₀, by simp [h0]⟩
    · exact Or.inr ⟨l, ⟨hl, hl_neg⟩, u, ⟨hu, hu_pos⟩, rfl⟩

/-- Forward soundness of single-variable Fourier–Motzkin elimination. -/
private theorem fmSat_elimLast_of_exists {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (x' : Fin n → ℚ) (y : ℚ) (hy : fmSat cs (Fin.snoc x' y)) :
    fmSat (fmElimLast cs) x' := by
  intro c hc
  rcases mem_fmElimLast_iff.mp hc with
    ⟨c₀, hc₀, h0, rfl⟩ | ⟨l, hl_mem, hl_neg, u, hu_mem, hu_pos, rfl⟩
  · simpa only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      h0, zero_mul, add_zero] using hy c₀ hc₀
  · have hl := hy l hl_mem
    have hu := hy u hu_mem
    simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      at hl hu ⊢
    set a := -l.coeff (Fin.last n)
    set b := u.coeff (Fin.last n)
    have hcomb : ∑ i : Fin n, (a * u.coeff i.castSucc + b * l.coeff i.castSucc) * x' i =
        b * (∑ i : Fin n, l.coeff i.castSucc * x' i + l.coeff (Fin.last n) * y) +
          a * (∑ i : Fin n, u.coeff i.castSucc * x' i + b * y) := by
      sum_ring [a]
    rw [hcomb, add_comm (a * u.rhs)]
    exact fmRel_mul_pos_add hu_pos (neg_pos.mpr hl_neg) hl hu

/-- Choosing a rational number satisfying finitely many pairwise-consistent strict/nonstrict lower
and upper bounds. -/
private theorem exists_rat_between_fm_bounds {α : Type*} (L U : List α)
    (loVal hiVal : α → ℚ) (isStrict : α → Bool)
    (hpair : ∀ l ∈ L, ∀ u ∈ U, fmRel (isStrict l || isStrict u) (loVal l) (hiVal u)) :
    ∃ y : ℚ, (∀ l ∈ L, fmRel (isStrict l) (loVal l) y) ∧
      (∀ u ∈ U, fmRel (isStrict u) y (hiVal u)) := by
  let _ : DecidableEq α := Classical.decEq α
  by_cases hL : L.toFinset.Nonempty
  · obtain ⟨l₀, hl₀L, hl₀_max⟩ := Finset.exists_max_image L.toFinset loVal hL
    have hl₀ : l₀ ∈ L := List.mem_toFinset.mp hl₀L
    by_cases hU : U.toFinset.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image U.toFinset hiVal hU
      have hu₀ : u₀ ∈ U := List.mem_toFinset.mp hu₀U
      by_cases hlt : loVal l₀ < hiVal u₀
      · refine ⟨(loVal l₀ + hiVal u₀) / 2, fun l hl => fmRel_of_lt ?_,
          fun u hu => fmRel_of_lt ?_⟩
        · linarith [hl₀_max l (List.mem_toFinset.mpr hl)]
        · linarith [hu₀_min u (List.mem_toFinset.mpr hu)]
      · have heq : loVal l₀ = hiVal u₀ :=
          le_antisymm (fmRel_le (hpair l₀ hl₀ u₀ hu₀)) (not_lt.mp hlt)
        refine ⟨loVal l₀, fun l hl => ?_, fun u hu => ?_⟩
        · cases hls : isStrict l
          · exact hl₀_max l (List.mem_toFinset.mpr hl)
          · have hp := hpair l hl u₀ hu₀
            simpa only [hls, Bool.true_or, fmRel_true, heq] using hp
        · cases hus : isStrict u
          · exact heq.le.trans (hu₀_min u (List.mem_toFinset.mpr hu))
          · have hp := hpair l₀ hl₀ u hu
            simpa only [hus, Bool.or_true, fmRel_true] using hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨loVal l₀ + 1,
        fun l hl => fmRel_of_lt (by linarith [hl₀_max l (List.mem_toFinset.mpr hl)]),
        fun u hu => (Finset.notMem_empty u (hU ▸ List.mem_toFinset.mpr hu)).elim⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    by_cases hU : U.toFinset.Nonempty
    · obtain ⟨u₀, _, hu₀_min⟩ := Finset.exists_min_image U.toFinset hiVal hU
      refine ⟨hiVal u₀ - 1,
        fun l hl => (Finset.notMem_empty l (hL ▸ List.mem_toFinset.mpr hl)).elim,
        fun u hu => fmRel_of_lt (by linarith [hu₀_min u (List.mem_toFinset.mpr hu)])⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      exact ⟨0, fun l hl => (Finset.notMem_empty l (hL ▸ List.mem_toFinset.mpr hl)).elim,
        fun u hu => (Finset.notMem_empty u (hU ▸ List.mem_toFinset.mpr hu)).elim⟩

private theorem fmSat_elimLast_iff {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (x' : Fin n → ℚ) :
    (∃ y : ℚ, fmSat cs (Fin.snoc x' y)) ↔ fmSat (fmElimLast cs) x' := by
  refine ⟨fun ⟨y, hy⟩ => fmSat_elimLast_of_exists cs x' y hy, fun helim => ?_⟩
  let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
  let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
  let loVal (l : FMConstraint (n + 1)) : ℚ :=
    ((∑ i : Fin n, l.coeff i.castSucc * x' i) - l.rhs) / (-l.coeff (Fin.last n))
  let hiVal (u : FMConstraint (n + 1)) : ℚ :=
    (u.rhs - ∑ i : Fin n, u.coeff i.castSucc * x' i) / u.coeff (Fin.last n)
  have hpair : ∀ l ∈ neg, ∀ u ∈ pos,
      fmRel (l.strict || u.strict) (loVal l) (hiVal u) := by
    intro l hl u hu
    obtain ⟨hl_mem, hl_neg⟩ := by simpa only [neg, List.mem_filter, decide_eq_true_eq] using hl
    obtain ⟨hu_mem, hu_pos⟩ := by simpa only [pos, List.mem_filter, decide_eq_true_eq] using hu
    have ha : 0 < -l.coeff (Fin.last n) := neg_pos.mpr hl_neg
    have hcond := helim _
      (mem_fmElimLast_iff.mpr (Or.inr ⟨l, hl_mem, hl_neg, u, hu_mem, hu_pos, rfl⟩))
    rw [FMConstraint.holds] at hcond
    rw [fmRel_div_div_iff ha hu_pos]
    have hdiff : ((∑ i : Fin n, l.coeff i.castSucc * x' i) - l.rhs) * u.coeff (Fin.last n) -
        (u.rhs - ∑ i : Fin n, u.coeff i.castSucc * x' i) * (-l.coeff (Fin.last n)) =
        (∑ i : Fin n, ((-l.coeff (Fin.last n)) * u.coeff i.castSucc +
            u.coeff (Fin.last n) * l.coeff i.castSucc) * x' i) -
          ((-l.coeff (Fin.last n)) * u.rhs + u.coeff (Fin.last n) * l.rhs) := by
      sum_ring
    cases hst : l.strict || u.strict <;> simp only [hst, fmRel_false, fmRel_true] at hcond ⊢ <;>
      linarith
  obtain ⟨y, hy_lo, hy_hi⟩ :=
    exists_rat_between_fm_bounds neg pos loVal hiVal FMConstraint.strict hpair
  refine ⟨y, fun c hc => ?_⟩
  simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rcases lt_trichotomy (c.coeff (Fin.last n)) 0 with hneg | hzero | hpos
  · have hlo := (fmRel_div_iff_of_pos (neg_pos.mpr hneg)).mp
      (hy_lo c (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩))
    cases hcs : c.strict <;> simp only [hcs, fmRel_false, fmRel_true] at hlo ⊢ <;> linarith
  · have hcond := helim _ (mem_fmElimLast_iff.mpr (Or.inl ⟨c, hc, hzero, rfl⟩))
    simpa only [FMConstraint.holds, hzero, zero_mul, add_zero] using hcond
  · have hhi := (fmRel_le_div_iff_of_pos hpos).mp
      (hy_hi c (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩))
    cases hcs : c.strict <;> simp only [hcs, fmRel_false, fmRel_true] at hhi ⊢ <;> linarith

private theorem fmFeasible_iff : ∀ {n : ℕ} (cs : List (FMConstraint n)),
    fmFeasible cs = true ↔ ∃ x : Fin n → ℚ, fmSat cs x
  | 0, cs => by
    have h0 : ∀ (c : FMConstraint 0) (x : Fin 0 → ℚ),
        (if c.strict then decide (0 < c.rhs) else decide (0 ≤ c.rhs)) = true ↔ c.holds x := by
      intro c x
      cases hcs : c.strict <;> simp [FMConstraint.holds, hcs]
    simp only [fmFeasible, List.all_eq_true, fmSat]
    exact ⟨fun h => ⟨Fin.elim0, fun c hc => (h0 c _).mp (h c hc)⟩,
      fun ⟨x, hx⟩ c hc => (h0 c x).mpr (hx c hc)⟩
  | n + 1, cs => by
    rw [fmFeasible, fmFeasible_iff]
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs x').mpr hx'
      exact ⟨Fin.snoc x' y, hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨x (Fin.last n), ?_⟩⟩
      rwa [show Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x from
        funext (Fin.lastCases (by simp) (fun _ => by simp))]

end FourierMotzkinCore

/-! ### Zonotope Decidability and Computable Lattice-Point Enumerators -/

/-- Rational linear inequality system encoding membership of `z` in the closed (`strict = false`)
`t`-dilated zonotope of `V` or the strict open-coefficient `InZonotopeRelInt V t z`
(`strict = true`, equal to `(t · Z(V))°` for `1 ≤ t`). -/
@[expose] def zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ)
    (strict : Bool) : List (FMConstraint m) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then 1 else 0, (t : ℚ), strict⟩
  let eqPos := (List.finRange d).map fun j =>
    ⟨fun i => (V i j : ℚ), (z j : ℚ), false⟩
  let eqNeg := (List.finRange d).map fun j =>
    ⟨fun i => -(V i j : ℚ), -(z j : ℚ), false⟩
  loBounds ++ hiBounds ++ eqPos ++ eqNeg

private theorem fmSat_zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) (lam : Fin m → ℚ) :
    fmSat (zonotopeConstraints V t z strict) lam ↔
      (∀ i : Fin m, fmRel strict 0 (lam i) ∧ fmRel strict (lam i) (t : ℚ)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ) := by
  simp only [fmSat, zonotopeConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  have hcomm : ∀ j : Fin d,
      ∑ i : Fin m, (V i j : ℚ) * lam i = ∑ i : Fin m, lam i * (V i j : ℚ) := fun j =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h
    refine ⟨fun i => ⟨(FMConstraint.holds_neg_unit i strict lam).mp
        (h _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))),
      (FMConstraint.holds_pos_unit i (t : ℚ) strict lam).mp
        (h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))⟩, fun j => ?_⟩
    have hp := (FMConstraint.holds_nonstrict_iff _ _ lam).mp (h _ (Or.inl (Or.inr ⟨j, rfl⟩)))
    have hn := (FMConstraint.holds_nonstrict_iff _ _ lam).mp (h _ (Or.inr ⟨j, rfl⟩))
    simp only [neg_mul, Finset.sum_neg_distrib] at hn
    linarith [hcomm j]
  · rintro ⟨hlam, heq⟩ c (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact (FMConstraint.holds_neg_unit i strict lam).mpr (hlam i).1
    · exact (FMConstraint.holds_pos_unit i (t : ℚ) strict lam).mpr (hlam i).2
    · rw [FMConstraint.holds_nonstrict_iff, hcomm j, ← heq j]
    · simp only [FMConstraint.holds_nonstrict_iff, neg_mul, Finset.sum_neg_distrib,
        hcomm j, ← heq j, le_refl]

/-- Computable Fourier–Motzkin feasibility test for membership in the closed (`strict = false`)
`t`-dilated zonotope or strict open-coefficient `InZonotopeRelInt V t z` (`strict = true`, equal
to `(t · Z(V))°` for `1 ≤ t`). -/
@[expose] def zonotopeFMFeasible {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) : Bool :=
  fmFeasible (zonotopeConstraints V t z strict)

/-- Soundness and completeness of `zonotopeFMFeasible`: it returns `true` iff `InZonotope V t z`
(`strict = false`) or `InZonotopeRelInt V t z` (`strict = true`, matching `(t · Z(V))°` for
`1 ≤ t`). -/
theorem zonotopeFMFeasible_eq_true_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) :
    zonotopeFMFeasible V t z strict = true ↔
      if strict then InZonotopeRelInt V t z else InZonotope V t z := by
  cases strict <;>
    simp only [zonotopeFMFeasible, fmFeasible_iff, fmSat_zonotopeConstraints, fmRel_false,
      fmRel_true, Bool.false_eq_true, ↓reduceIte, InZonotope, InZonotopeRelInt]

/-- Computable Fourier–Motzkin decidability of `InZonotope V t z`. -/
instance instDecidableInZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotope V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z false = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z false)

/-- Computable Fourier–Motzkin decidability of `InZonotopeRelInt V t z`. -/
instance instDecidableInZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotopeRelInt V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z true = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z true)

/-- Computable finite set of integer lattice points in the closed `t`-dilated zonotope. -/
@[expose] def zonotopeLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotope V t z)

/-- Computable finite set of integer lattice points satisfying `InZonotopeRelInt V t z` (equal to
the relative-interior lattice points `(t · Z(V))° ∩ ℤ^d` for `1 ≤ t`). -/
@[expose] def zonotopeRelIntLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotopeRelInt V t z)

private theorem abs_sum_mul_le_box {m : ℕ} {t : ℕ} {lam : Fin m → ℚ}
    (hlam : ∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) (v : Fin m → ℤ) :
    |∑ i : Fin m, lam i * (v i : ℚ)| ≤ ((t : ℤ) * ∑ i : Fin m, |v i| : ℚ) := by
  calc |∑ i : Fin m, lam i * (v i : ℚ)|
      ≤ ∑ i : Fin m, |lam i * (v i : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, lam i * |(v i : ℚ)| :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hlam i).1]
    _ ≤ ∑ i : Fin m, (t : ℚ) * |(v i : ℚ)| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlam i).2 (abs_nonneg _)
    _ = ((t : ℤ) * ∑ i : Fin m, |v i| : ℚ) := by
        rw [← Finset.mul_sum]
        push_cast
        rfl

private theorem mem_zonotope_box_of_inZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (hz : InZonotope V t z) (j : Fin d) :
    -((t : ℤ) * ∑ i : Fin m, |V i j|) ≤ z j ∧ z j ≤ (t : ℤ) * ∑ i : Fin m, |V i j| := by
  obtain ⟨lam, hlam, heq⟩ := hz
  have hQ : ((|z j| : ℤ) : ℚ) ≤ (((t : ℤ) * ∑ i : Fin m, |V i j| : ℤ) : ℚ) := by
    simpa [heq j] using abs_sum_mul_le_box hlam (fun i => V i j)
  exact abs_le.mp (by exact_mod_cast hQ)

/-- Exact membership characterization for `zonotopeLatticePts` and `zonotopeRelIntLatticePts`. -/
theorem mem_zonotopeLatticePts_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    (z ∈ zonotopeLatticePts V t ↔ InZonotope V t z) ∧
    (z ∈ zonotopeRelIntLatticePts V t ↔ InZonotopeRelInt V t z) := by
  refine ⟨?_, ?_⟩
  · simp only [zonotopeLatticePts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hz j => mem_zonotope_box_of_inZonotope V t z hz j
  · simp only [zonotopeRelIntLatticePts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      decide_eq_true_eq, and_iff_right_iff_imp]
    rintro ⟨lam, hlam, heq⟩ j
    exact mem_zonotope_box_of_inZonotope V t z
      ⟨lam, fun i => ⟨(hlam i).1.le, (hlam i).2.le⟩, heq⟩ j

/-! ### Multi-Variable Elimination and 1D Zonotope Fiber Intervals -/

section ZonotopeFiberIntervals

private def fmElimMany {k : ℕ} : ∀ {n : ℕ}, List (FMConstraint (k + n)) → List (FMConstraint k)
  | 0, cs => cs
  | _ + 1, cs => fmElimMany (fmElimLast cs)

private theorem fmElimMany_all_nonstrict {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))),
      (∀ c ∈ cs, c.strict = false) → ∀ c ∈ fmElimMany cs, c.strict = false
  | 0, _, hns => hns
  | _ + 1, cs, hns =>
    fmElimMany_all_nonstrict (fmElimLast cs) fun c hc => by
      rcases mem_fmElimLast_iff.mp hc with
        ⟨c₀, hc₀, _, rfl⟩ | ⟨l, hl, _, u, hu, _, rfl⟩
      · exact hns c₀ hc₀
      · simp [hns l hl, hns u hu]

private def fmAppend {k : ℕ} : ∀ {n : ℕ}, (Fin k → ℚ) → (Fin n → ℚ) → Fin (k + n) → ℚ
  | 0, x, _ => x
  | _ + 1, x, w => Fin.snoc (fmAppend x fun i => w i.castSucc) (w (Fin.last _))

private theorem fmAppend_castAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (j : Fin k),
      fmAppend x w (Fin.castAdd n j) = x j
  | 0, _, _, _ => rfl
  | n + 1, x, w, j => by
    rw [show Fin.castAdd (n + 1) j = (Fin.castAdd n j).castSucc from rfl, fmAppend,
      Fin.snoc_castSucc, fmAppend_castAdd]

private theorem fmAppend_natAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (i : Fin n),
      fmAppend x w (Fin.natAdd k i) = w i
  | 0, _, _, i => i.elim0
  | n + 1, x, w, i =>
    Fin.lastCases
      (by
        rw [show Fin.natAdd k (Fin.last n) = Fin.last (k + n) from Fin.ext (by simp), fmAppend]
        exact Fin.snoc_last _ _)
      (fun i' => by
        rw [show Fin.natAdd k i'.castSucc = (Fin.natAdd k i').castSucc from Fin.ext (by simp),
          fmAppend, Fin.snoc_castSucc, fmAppend_natAdd]) i

private theorem fmSat_elimMany_iff {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))) (x : Fin k → ℚ),
      (∃ w : Fin n → ℚ, fmSat cs (fmAppend x w)) ↔ fmSat (fmElimMany cs) x
  | 0, cs, x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | n + 1, cs, x => by
    rw [fmElimMany, ← fmSat_elimMany_iff (fmElimLast cs) x]
    refine ⟨fun ⟨w, hw⟩ =>
        ⟨fun i => w i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨w (Fin.last n), hw⟩⟩,
      fun ⟨w', hw'⟩ => ?_⟩
    obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs (fmAppend x w')).mpr hw'
    exact ⟨Fin.snoc w' y, by simpa only [fmAppend, Fin.snoc_castSucc, Fin.snoc_last] using hy⟩

private def zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ)
    (x' : Fin d' → ℤ) (strict : Bool) : List (FMConstraint (1 + m)) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then 1 else 0, (t : ℚ), strict⟩
  let projPos := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      (x' j : ℚ), false⟩
  let projNeg := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      -(x' j : ℚ), false⟩
  let lastPos : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then -1 else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  let lastNeg : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 1 else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  loBounds ++ hiBounds ++ projPos ++ projNeg ++ [lastPos, lastNeg]

private theorem sum_fmAppend_split {m : ℕ} (c₀ : ℚ) (f : Fin m → ℚ) (y : ℚ) (lam : Fin m → ℚ) :
    ∑ k : Fin (1 + m),
        (if h : k.val = 0 then c₀ else f ⟨k.val - 1, by omega⟩) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      c₀ * y + ∑ i : Fin m, lam i * f i := by
  rw [Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [fmAppend_castAdd, Fin.val_castAdd, Fin.val_zero, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : (Fin.natAdd 1 i).val ≠ 0 := by simp
  rw [dite_eq_right hne, fmAppend_natAdd, mul_comm]
  congr 2
  exact Fin.ext (by simp)

private theorem fmSat_zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ)
    (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool) (y : ℚ) (lam : Fin m → ℚ) :
    fmSat (zonotopeFiberConstraints V' t x' strict) (fmAppend (fun _ : Fin 1 => y) lam) ↔
      (∀ i : Fin m, fmRel strict 0 (lam i) ∧ fmRel strict (lam i) (t : ℚ)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (V' i j.castSucc : ℚ)) ∧
      y = ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
  have hsplit_neg : ∀ (c₀ : ℚ) (f : Fin m → ℚ),
      ∑ k : Fin (1 + m),
          (if h : k.val = 0 then c₀ else -f ⟨k.val - 1, by omega⟩) *
            fmAppend (fun _ : Fin 1 => y) lam k =
        c₀ * y - ∑ i : Fin m, lam i * f i := fun c₀ f => by
    simpa [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using
      sum_fmAppend_split c₀ (fun i => -f i) y lam
  simp only [fmSat, zonotopeFiberConstraints, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun i => ⟨?_, ?_⟩, fun j => ?_, ?_⟩
    · simpa only [FMConstraint.holds_neg_unit, fmAppend_natAdd] using
        h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
    · simpa only [FMConstraint.holds_pos_unit, fmAppend_natAdd] using
        h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · have hp := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      have hn := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inl (Or.inr ⟨j, rfl⟩)))
      rw [sum_fmAppend_split 0 (fun i => (V' i j.castSucc : ℚ)) y lam] at hp
      rw [hsplit_neg 0 (fun i => (V' i j.castSucc : ℚ))] at hn
      linarith
    · have hp := (FMConstraint.holds_nonstrict_iff _ _ _).mp (h _ (Or.inr (Or.inl rfl)))
      have hn := (FMConstraint.holds_nonstrict_iff _ _ _).mp (h _ (Or.inr (Or.inr rfl)))
      rw [sum_fmAppend_split (-1) (fun i => (V' i (Fin.last d') : ℚ)) y lam] at hp
      rw [hsplit_neg 1 (fun i => (V' i (Fin.last d') : ℚ))] at hn
      linarith
  · rintro ⟨hlam, hproj, hlast⟩ c ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | rfl | rfl)
    · simpa only [FMConstraint.holds_neg_unit, fmAppend_natAdd] using (hlam i).1
    · simpa only [FMConstraint.holds_pos_unit, fmAppend_natAdd] using (hlam i).2
    · rw [FMConstraint.holds_nonstrict_iff,
        sum_fmAppend_split 0 (fun i => (V' i j.castSucc : ℚ)) y lam, zero_mul, zero_add, ← hproj j]
    · rw [FMConstraint.holds_nonstrict_iff,
        hsplit_neg 0 (fun i => (V' i j.castSucc : ℚ)), zero_mul, zero_sub, ← hproj j]
    · rw [FMConstraint.holds_nonstrict_iff,
        sum_fmAppend_split (-1) (fun i => (V' i (Fin.last d') : ℚ)) y lam, ← hlast]
      linarith
    · rw [FMConstraint.holds_nonstrict_iff,
        hsplit_neg 1 (fun i => (V' i (Fin.last d') : ℚ)), ← hlast]
      linarith

/-- A feasible bounded 1-variable Fourier–Motzkin constraint list must contain both a negative-
coefficient (lower-bound) and a positive-coefficient (upper-bound) constraint. -/
private theorem fmSat_oneVar_sign_nonempty (cs₁ : List (FMConstraint 1))
    {y₀ B : ℚ} (hy₀ : fmSat cs₁ (fun _ => y₀))
    (hB : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) :
    (∃ c ∈ cs₁, c.coeff 0 < 0) ∧ (∃ c ∈ cs₁, 0 < c.coeff 0) := by
  have hstep : ∀ y₁ : ℚ, (∀ c ∈ cs₁, c.coeff 0 * y₁ ≤ c.coeff 0 * y₀) → |y₁| ≤ B := fun y₁ hmul =>
    hB y₁ fun c hc => by
      have hc0 := hy₀ c hc
      simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
      exact fmRel_le_trans (hmul c hc) hc0
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hb := hstep (min (y₀ - 1) (-B - 1)) fun c hc =>
      mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (by linarith)) (hno c hc)
    linarith [min_le_right (y₀ - 1) (-B - 1), (abs_le.mp hb).1]
  · by_contra hno
    push Not at hno
    have hb := hstep (max (y₀ + 1) (B + 1)) fun c hc =>
      mul_le_mul_of_nonpos_left (le_trans (by linarith) (le_max_left _ _)) (hno c hc)
    linarith [le_max_right (y₀ + 1) (B + 1), (abs_le.mp hb).2]

private theorem fmSat_oneVar_bounds (cs₁ : List (FMConstraint 1))
    (hne : ∃ y₀ : ℚ, fmSat cs₁ (fun _ => y₀))
    (hbdd : ∃ B : ℚ, ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) :
    ∃ a b : ℚ, a ≤ b ∧
      (∀ y : ℚ, fmSat cs₁ (fun _ => y) → a ≤ y ∧ y ≤ b) ∧
      (∀ y : ℚ, a < y → y < b → fmSat cs₁ (fun _ => y)) ∧
      ((∀ c ∈ cs₁, c.strict = false) → ∀ y : ℚ, a ≤ y → y ≤ b → fmSat cs₁ (fun _ => y)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  let _ : DecidableEq (FMConstraint 1) := Classical.decEq _
  let neg := cs₁.filter fun c => decide (c.coeff 0 < 0)
  let pos := cs₁.filter fun c => decide (0 < c.coeff 0)
  let bnd (c : FMConstraint 1) : ℚ := c.rhs / c.coeff 0
  obtain ⟨⟨cn, hcn_mem, hcn_neg⟩, ⟨cp, hcp_mem, hcp_pos⟩⟩ := fmSat_oneVar_sign_nonempty cs₁ hy₀ hB
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image neg.toFinset bnd
    ⟨cn, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcn_mem, decide_eq_true hcn_neg⟩)⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Finset.exists_min_image pos.toFinset bnd
    ⟨cp, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcp_mem, decide_eq_true hcp_pos⟩)⟩
  have hbound : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → bnd l₀ ≤ y ∧ y ≤ bnd u₀ := by
    intro y hy
    obtain ⟨hl_mem, hl_neg⟩ := by
      simpa only [neg, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using hl₀_mem
    obtain ⟨hu_mem, hu_pos⟩ := by
      simpa only [pos, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using hu₀_mem
    have hly := fmRel_le (by simpa only [FMConstraint.holds, Fin.sum_univ_one] using hy l₀ hl_mem)
    have huy := fmRel_le (by simpa only [FMConstraint.holds, Fin.sum_univ_one] using hy u₀ hu_mem)
    exact ⟨(div_le_iff_of_neg hl_neg).mpr (by linarith), (le_div_iff₀ hu_pos).mpr (by linarith)⟩
  have hsat : ∀ (strict : Bool) (y : ℚ), (strict = false → ∀ c ∈ cs₁, c.strict = false) →
      fmRel strict (bnd l₀) y → fmRel strict y (bnd u₀) → fmSat cs₁ (fun _ => y) := by
    intro strict y hns hlo hhi c hc
    simp only [FMConstraint.holds, Fin.sum_univ_one]
    rcases lt_trichotomy (c.coeff 0) 0 with hneg | hzero | hpos
    · have hle := hl₀_max c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩))
      have h1 := (fmRel_div_iff_of_neg hneg).mp (fmRel_le_trans hle hlo)
      cases strict
      · rw [hns rfl c hc]
        simpa only [fmRel_false, mul_comm] using h1
      · exact fmRel_of_lt (by simpa only [fmRel_true, mul_comm] using h1)
    · simpa only [FMConstraint.holds, Fin.sum_univ_one, hzero, zero_mul] using hy₀ c hc
    · have hle := hu₀_min c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩))
      have h1 := (fmRel_le_div_iff_of_pos hpos).mp (fmRel_trans_le hhi hle)
      cases strict
      · rw [hns rfl c hc]
        simpa only [fmRel_false, mul_comm] using h1
      · exact fmRel_of_lt (by simpa only [fmRel_true, mul_comm] using h1)
  have hy₀_bnd := hbound y₀ hy₀
  exact ⟨bnd l₀, bnd u₀, le_trans hy₀_bnd.1 hy₀_bnd.2, hbound,
    fun y hlo hhi => hsat true y (by simp) hlo hhi,
    fun hns y hlo hhi => hsat false y (fun _ => hns) hlo hhi⟩

private theorem zonotope_fiber_fmElim_spec {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool)
    (hx' : ∃ lam : Fin m → ℚ,
      (∀ i, fmRel strict 0 (lam i) ∧ fmRel strict (lam i) (t : ℚ)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) :
    (∀ y : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, fmRel strict 0 (lam i) ∧ fmRel strict (lam i) (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ∧
    (∃ y₀ : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y₀)) ∧
    (∃ B : ℚ, ∀ y : ℚ,
      fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y) → |y| ≤ B) := by
  have hiff : ∀ y : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, fmRel strict 0 (lam i) ∧ fmRel strict (lam i) (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ) := fun y =>
    (fmSat_elimMany_iff _ _).symm.trans <| exists_congr fun lam =>
      fmSat_zonotopeFiberConstraints V' t x' strict y lam
  refine ⟨hiff, ?_, ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := hx'
    exact ⟨∑ i, lam i * (V' i (Fin.last d') : ℚ), (hiff _).mpr ⟨lam, hlam, heq, rfl⟩⟩
  · refine ⟨((t : ℤ) * ∑ i : Fin m, |V' i (Fin.last d')| : ℚ), fun y hy => ?_⟩
    obtain ⟨lam, hlam, _, rfl⟩ := (hiff y).mp hy
    exact abs_sum_mul_le_box (fun i => ⟨fmRel_le (hlam i).1, fmRel_le (hlam i).2⟩)
      (fun i => V' i (Fin.last d'))

/-- Every fiber of a closed `t`-dilated zonotope over a projected lattice point `x'` is a closed
rational interval `[a, b]`. -/
theorem exists_zonotope_fiber_closed_bounds {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotope (fun i j => V' i j.castSucc) t x') :
    ∃ a b : ℚ, a ≤ b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a ≤ y ∧ y ≤ b) := by
  obtain ⟨hiff, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' false hx'
  have hns : ∀ c ∈ fmElimMany (zonotopeFiberConstraints V' t x' false), c.strict = false := by
    refine fmElimMany_all_nonstrict _ fun c hc => ?_
    simp only [zonotopeFiberConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl | rfl) <;> rfl
  obtain ⟨a, b, hab, hfwd, _, hbwd⟩ := fmSat_oneVar_bounds _ hne hbdd
  exact ⟨a, b, hab, fun y => (hiff y).symm.trans ⟨hfwd y, fun h => hbwd hns y h.1 h.2⟩⟩

/-- In the non-coloop case, every fiber of the relative interior `(t · Z(V'))°` over a projected
interior lattice point `x'` is a nonempty open rational interval `(a, b)`. -/
theorem exists_zonotope_fiber_open_bounds_noncoloop {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotopeRelInt (fun i j => V' i j.castSucc) t x')
    (hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0) :
    ∃ a b : ℚ, a < b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 < lam i ∧ lam i < (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a < y ∧ y < b) := by
  obtain ⟨c₀, hc₀_proj, hc₀_last⟩ := hnc
  let s := ∑ i, c₀ i * (V' i (Fin.last d') : ℚ)
  let c : Fin m → ℚ := fun i => c₀ i / s
  have hc_proj : ∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0 := fun j => by
    have h1 : ∑ i, c i * (V' i j.castSucc : ℚ) = (∑ i, c₀ i * (V' i j.castSucc : ℚ)) / s := by
      sum_ring [c]
    rw [h1, hc₀_proj j, zero_div]
  have hc_last : ∑ i, c i * (V' i (Fin.last d') : ℚ) = 1 := by
    have h1 : ∑ i, c i * (V' i (Fin.last d') : ℚ) = s / s := by sum_ring [s, c]
    rw [h1, div_self hc₀_last]
  obtain ⟨hiff, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' true hx'
  obtain ⟨a, b, _, hfwd, hbwd, _⟩ := fmSat_oneVar_bounds _ hne hbdd
  have hstrict : ∀ y : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' true)) (fun _ => y) →
      a < y ∧ y < b := by
    intro y hy
    obtain ⟨lam, hlam, hproj, rfl⟩ := (hiff y).mp hy
    have hne_m : (univ : Finset (Fin m)).Nonempty := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hc_last
      · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let margin (i : Fin m) : ℚ := min (lam i) ((t : ℚ) - lam i) / (|c i| + 1)
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image univ margin hne_m
    have hm₀ : 0 < margin i₀ := div_pos (lt_min (hlam i₀).1 (sub_pos.mpr (hlam i₀).2))
      (by linarith [abs_nonneg (c i₀)])
    let ε := margin i₀ / 2
    have hε : 0 < ε := half_pos hm₀
    have hpert : ∀ δ : ℚ, |δ| ≤ ε →
        fmSat (fmElimMany (zonotopeFiberConstraints V' t x' true))
          (fun _ => (∑ i, lam i * (V' i (Fin.last d') : ℚ)) + δ) := fun δ hδ =>
      (hiff _).mpr ⟨fun i => lam i + δ * c i, fun i => by
        have hpos_den : 0 < |c i| + 1 := by linarith [abs_nonneg (c i)]
        have hlt_ε : ε < margin i := by
          have := hi₀_min i (Finset.mem_univ _)
          dsimp only [ε]
          linarith
        have hbc : |δ * c i| < min (lam i) ((t : ℚ) - lam i) := by
          rw [abs_mul, ← div_mul_cancel₀ (min (lam i) ((t : ℚ) - lam i)) hpos_den.ne']
          calc |δ| * |c i| ≤ ε * |c i| := mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
            _ ≤ ε * (|c i| + 1) := by nlinarith [hε]
            _ < margin i * (|c i| + 1) := mul_lt_mul_of_pos_right hlt_ε hpos_den
        have habs := abs_lt.mp hbc
        exact ⟨(fmRel_true _ _).mpr (by linarith [habs.1, min_le_left (lam i) ((t : ℚ) - lam i)]),
          (fmRel_true _ _).mpr (by linarith [habs.2, min_le_right (lam i) ((t : ℚ) - lam i)])⟩,
        fun j => by
          rw [hproj j]
          have h0 : ∑ i, (lam i + δ * c i) * (V' i j.castSucc : ℚ) =
              (∑ i, lam i * (V' i j.castSucc : ℚ)) +
                δ * ∑ i, c i * (V' i j.castSucc : ℚ) := by sum_ring
          rw [h0, hc_proj j, mul_zero, add_zero],
        by
          have h1 : ∑ i, (lam i + δ * c i) * (V' i (Fin.last d') : ℚ) =
              (∑ i, lam i * (V' i (Fin.last d') : ℚ)) +
                δ * ∑ i, c i * (V' i (Fin.last d') : ℚ) := by sum_ring
          rw [h1, hc_last, mul_one]⟩
    exact ⟨by linarith [(hfwd _ (hpert (-ε) (by rw [abs_neg, abs_of_pos hε]))).1],
      by linarith [(hfwd _ (hpert ε (by rw [abs_of_pos hε]))).2]⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_st := hstrict y₀ hy₀
  exact ⟨a, b, lt_trans hy₀_st.1 hy₀_st.2, fun y =>
    (hiff y).symm.trans ⟨hstrict y, fun h => hbwd y h.1 h.2⟩⟩

end ZonotopeFiberIntervals

end Cslib.Combinatorics.OrderedFieldConvexity
