/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.NoetherBound
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Foundations.Combinatorics.InclusionMatrix
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Richman's Unipotent Representation and Modular Polynomial-Lift Degree Constraint

Constructs D. R. Richman's (*Adv. Math.* 81, 1990; *Adv. Math.* 124, 1996) unipotent `m`-copy
vector representation `richmanRep p m` of `Multiplicative (ZMod p)` on `2m` variables over
`ZMod p`, defines Richman's transfer invariant `richmanInvariant p m`, and establishes the key
modular degree constraint `richman_invariant_ydeg_le_xdeg` via inclusion-matrix injectivity on
fiber-count blocks.

## Main results

- `Cslib.Algebra.InvariantTheory.polyAct_richmanRep_X`: coordinate action `x_r ↦ x_r`,
  `y_r ↦ y_r + t * x_r` of `richmanRep p m`.
- `Cslib.Algebra.InvariantTheory.richman_invariant_ydeg_le_xdeg`: for every
  `richmanRep p m`-invariant `h` and every monomial `α ∈ h.support` with pair degrees `< p` and
  total `x`-degree `< p - 1`, the total `y`-degree satisfies
  `∑ r, α (richmanY r) ≤ ∑ r, α (richmanX r)`.

## Implementation notes

The proof of `richman_invariant_ydeg_le_xdeg` lifts `x_r ↦ x_r, y_r ↦ y_r + T * x_r` over
`Polynomial (ZMod p)` (`richmanLift`), notes that for `dx + 1 < p` the lifted coefficient
polynomial has degree `< p` and vanishes on all of `ZMod p` (hence is identically zero), extracts
its `T^1`-coefficient recurrence, and feeds that recurrence into `binomial_block_lift_injective`,
which reduces to `Cslib.ForMathlib.Finset.eq_zero_of_sum_powersetCard_eq_zero`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.InvariantTheory

open Cslib.ForMathlib.Finset (sum_sum_powersetCard_erase eq_zero_of_sum_powersetCard_eq_zero)

open scoped BigOperators

section RichmanCoordinates

/-- First-half coordinate index `x_r` (`0 ≤ r < m`) in Richman's `2m`-variable polynomial ring. -/
@[expose] def richmanX {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨r.val, Nat.lt_of_lt_of_eq (Nat.lt_add_left m r.isLt) (Nat.two_mul m).symm⟩

/-- Second-half coordinate index `y_r` (`m ≤ m + r < 2m`) in Richman's `2m`-variable polynomial
ring. -/
@[expose] def richmanY {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨m + r.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left r.isLt m) (Nat.two_mul m).symm⟩

/-- Exponent vector in `Fin (2 * m) →₀ ℕ` with `x_r`-exponent `a r` and `y_r`-exponent `c r - a r`.
-/
noncomputable def richmanMonom {m : ℕ} (c a : Fin m → ℕ) : Fin (2 * m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j =>
    if h : j.val < m then a ⟨j.val, h⟩
    else c ⟨j.val - m, by omega⟩ - a ⟨j.val - m, by omega⟩

/-- Value of `richmanMonom c a` at the `x_r` coordinate. -/
@[simp]
theorem richmanMonom_X {m : ℕ} (c a : Fin m → ℕ) (r : Fin m) :
    richmanMonom c a (richmanX r) = a r := by
  simp only [richmanMonom, richmanX, Finsupp.coe_equivFunOnFinite_symm, r.isLt, ↓reduceDIte]

/-- Value of `richmanMonom c a` at the `y_r` coordinate. -/
@[simp]
theorem richmanMonom_Y {m : ℕ} (c a : Fin m → ℕ) (r : Fin m) :
    richmanMonom c a (richmanY r) = c r - a r := by
  have hnot : ¬ (m + r.val < m) := by omega
  have hsub : (⟨m + r.val - m, by omega⟩ : Fin m) = r := Fin.ext (by simp)
  simp only [richmanMonom, richmanY, Finsupp.coe_equivFunOnFinite_symm, hnot, ↓reduceDIte, hsub]

private theorem eq_richmanY_of_not_lt {m : ℕ} {j : Fin (2 * m)} (hlt : ¬ j.val < m) :
    j = richmanY ⟨j.val - m, by omega⟩ := by
  apply Fin.ext
  change j.val = m + (j.val - m)
  omega

/-- Equivalence splitting `Fin (2 * m)` into its `x`-coordinates and `y`-coordinates. -/
def richmanSplitEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)

/-- Action of `richmanSplitEquiv m` on left-half indices. -/
@[simp]
theorem richmanSplitEquiv_inl (m : ℕ) (r : Fin m) :
    richmanSplitEquiv m (Sum.inl r) = richmanX r :=
  Fin.ext (by simp [richmanSplitEquiv, richmanX])

/-- Action of `richmanSplitEquiv m` on right-half indices. -/
@[simp]
theorem richmanSplitEquiv_inr (m : ℕ) (r : Fin m) :
    richmanSplitEquiv m (Sum.inr r) = richmanY r :=
  Fin.ext (by simp [richmanSplitEquiv, richmanY, add_comm])

end RichmanCoordinates

section RichmanRep

variable (p : ℕ) [Fact p.Prime]

private theorem richmanMat_mul (m : ℕ) (a b : ZMod p) :
    (Matrix.of fun i j : Fin (2 * m) =>
        (if i = j then (1 : ZMod p) else 0) +
          (if i.val < m ∧ j.val = m + i.val then a else 0)) *
      (Matrix.of fun i j : Fin (2 * m) =>
        (if i = j then (1 : ZMod p) else 0) +
          (if i.val < m ∧ j.val = m + i.val then b else 0)) =
    Matrix.of fun i j : Fin (2 * m) =>
      (if i = j then (1 : ZMod p) else 0) +
        (if i.val < m ∧ j.val = m + i.val then a + b else 0) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply]
  -- The strictly upper-triangular nilpotent part squares to zero.
  have hsplit : ∀ j : Fin (2 * m),
      ((if i = j then (1 : ZMod p) else 0) +
        (if i.val < m ∧ j.val = m + i.val then a else 0)) *
      ((if j = k then (1 : ZMod p) else 0) +
        (if j.val < m ∧ k.val = m + j.val then b else 0)) =
      (if i = j then (if j = k then (1 : ZMod p) else 0) else 0) +
      (if i = j then (if j.val < m ∧ k.val = m + j.val then b else 0) else 0) +
      (if j = k then (if i.val < m ∧ j.val = m + i.val then a else 0) else 0) := by
    intro j
    have hzero : (if i.val < m ∧ j.val = m + i.val then a else 0) *
        (if j.val < m ∧ k.val = m + j.val then b else 0) = 0 := by
      split_ifs with h1 h2
      · omega
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    have h1 : (if i = j then (1 : ZMod p) else 0) *
        (if j = k then (1 : ZMod p) else 0) =
        if i = j then (if j = k then (1 : ZMod p) else 0) else 0 := by
      split_ifs <;> simp
    have h2 : (if i = j then (1 : ZMod p) else 0) *
        (if j.val < m ∧ k.val = m + j.val then b else 0) =
        if i = j then (if j.val < m ∧ k.val = m + j.val then b else 0) else 0 := by
      split_ifs <;> simp
    have h3 : (if i.val < m ∧ j.val = m + i.val then a else 0) *
        (if j = k then (1 : ZMod p) else 0) =
        if j = k then (if i.val < m ∧ j.val = m + i.val then a else 0) else 0 := by
      split_ifs <;> simp
    calc _ = (if i = j then (1 : ZMod p) else 0) * (if j = k then (1 : ZMod p) else 0) +
          (if i = j then (1 : ZMod p) else 0) *
            (if j.val < m ∧ k.val = m + j.val then b else 0) +
          (if i.val < m ∧ j.val = m + i.val then a else 0) *
            (if j = k then (1 : ZMod p) else 0) +
          (if i.val < m ∧ j.val = m + i.val then a else 0) *
            (if j.val < m ∧ k.val = m + j.val then b else 0) := by ring
      _ = _ := by rw [h1, h2, h3, hzero, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private theorem richmanMat_zero (m : ℕ) :
    (Matrix.of fun i j : Fin (2 * m) =>
      (if i = j then (1 : ZMod p) else 0) +
        (if i.val < m ∧ j.val = m + i.val then (0 : ZMod p) else 0)) = 1 := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply, ite_self, add_zero]

/-- Richman's unipotent `m`-copy vector representation of `Multiplicative (ZMod p)` on
`Fin (2 * m) → ZMod p`, acting by `x_r ↦ x_r` and `y_r ↦ y_r + t * x_r`. -/
@[expose] noncomputable def richmanRep (m : ℕ) :
    Multiplicative (ZMod p) →* Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod p) where
  toFun g :=
    { val := Matrix.of fun i j =>
        (if i = j then (1 : ZMod p) else 0) +
          (if i.val < m ∧ j.val = m + i.val then Multiplicative.toAdd g else 0)
      inv := Matrix.of fun i j =>
        (if i = j then (1 : ZMod p) else 0) +
          (if i.val < m ∧ j.val = m + i.val then -(Multiplicative.toAdd g) else 0)
      val_inv := by rw [richmanMat_mul, add_neg_cancel, richmanMat_zero]
      inv_val := by rw [richmanMat_mul, neg_add_cancel, richmanMat_zero] }
  map_one' := by
    apply Units.ext
    simpa only [Units.val_one, toAdd_one] using richmanMat_zero p m
  map_mul' g h := by
    apply Units.ext
    simpa only [Units.val_mul, toAdd_mul] using
      (richmanMat_mul p m (Multiplicative.toAdd g) (Multiplicative.toAdd h)).symm

/-- Action of `richmanRep p m` on the coordinate generators `x_r` and `y_r`. -/
theorem polyAct_richmanRep_X {m : ℕ} (g : Multiplicative (ZMod p)) (r : Fin m) :
    polyAct (richmanRep p m) g (MvPolynomial.X (richmanX r)) = MvPolynomial.X (richmanX r) ∧
    polyAct (richmanRep p m) g (MvPolynomial.X (richmanY r)) =
      MvPolynomial.X (richmanY r) +
        MvPolynomial.C (Multiplicative.toAdd g) * MvPolynomial.X (richmanX r) := by
  constructor
  · simp only [polyAct, MvPolynomial.aeval_X, richmanRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply]
    have hterm : ∀ j : Fin (2 * m),
        MvPolynomial.C ((if j = richmanX r then (1 : ZMod p) else 0) +
          (if j.val < m ∧ (richmanX r).val = m + j.val then Multiplicative.toAdd g else 0)) *
          MvPolynomial.X j =
        if j = richmanX r then MvPolynomial.X j else 0 := by
      intro j
      have hno : ¬ (j.val < m ∧ (richmanX r).val = m + j.val) := by
        intro ⟨_, h⟩
        have hr : (richmanX r).val < m := r.isLt
        omega
      simp only [hno, ↓reduceIte, add_zero]
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [polyAct, MvPolynomial.aeval_X, richmanRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply]
    have hterm : ∀ j : Fin (2 * m),
        MvPolynomial.C ((if j = richmanY r then (1 : ZMod p) else 0) +
          (if j.val < m ∧ (richmanY r).val = m + j.val then Multiplicative.toAdd g else 0)) *
          MvPolynomial.X j =
        (if j = richmanY r then MvPolynomial.X j else 0) +
        (if j = richmanX r then
          MvPolynomial.C (Multiplicative.toAdd g) * MvPolynomial.X j
        else 0) := by
      intro j
      have hiff : (j.val < m ∧ (richmanY r).val = m + j.val) ↔ j = richmanX r := by
        constructor
        · intro ⟨_, h⟩
          exact Fin.ext (by
            change j.val = r.val
            have hyr : (richmanY r).val = m + r.val := rfl
            omega)
        · intro h
          subst h
          exact ⟨r.isLt, rfl⟩
      rw [if_congr hiff rfl rfl, map_add, add_mul]
      congr 1 <;> split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Richman's transfer invariant `∑_{t : ZMod p} ∏_{r < m} (y_r + t * x_r)^{p - 1}` of degree
`m * (p - 1)`. -/
@[expose] noncomputable def richmanInvariant (m : ℕ) : MvPolynomial (Fin (2 * m)) (ZMod p) :=
  ∑ t : ZMod p, ∏ r : Fin m,
    (MvPolynomial.X (richmanY r) + MvPolynomial.C t * MvPolynomial.X (richmanX r)) ^ (p - 1)

end RichmanRep

section BinomialBlockLift

variable (p : ℕ) [Fact p.Prime]

private theorem zmod_choose_ne_zero_of_lt {c k : ℕ} (hc : c < p) (hk : k ≤ c) :
    (c.choose k : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hdvd : p ∣ c.choose k := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hmul : c.choose k * k.factorial * (c - k).factorial = c.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hdvd_fac : p ∣ c.factorial := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle := hp.dvd_factorial.mp hdvd_fac
  omega

/-- Fiber-count vector of a subset `A ⊆ Σ r : Fin m, Fin (c r)`. -/
private def fiberCount {m : ℕ} (c : Fin m → ℕ) (A : Finset (Σ r : Fin m, Fin (c r)))
    (r : Fin m) : ℕ :=
  (A.filter (fun x => x.fst = r)).card

private theorem fiberCount_le {m : ℕ} (c : Fin m → ℕ)
    (A : Finset (Σ r : Fin m, Fin (c r))) (r : Fin m) :
    fiberCount c A r ≤ c r := by
  have hsub : A.filter (fun x => x.fst = r) ⊆
      (Finset.univ : Finset (Fin (c r))).map ⟨fun i => ⟨r, i⟩, fun _ _ h => by injection h⟩ := by
    intro x hx
    rcases x with ⟨r', i⟩
    have hr : r' = r := (Finset.mem_filter.mp hx).right
    subst hr
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  calc fiberCount c A r ≤ _ := Finset.card_le_card hsub
    _ = c r := by rw [Finset.card_map, Finset.card_fin]

private theorem sum_fiberCount {m : ℕ} (c : Fin m → ℕ)
    (A : Finset (Σ r : Fin m, Fin (c r))) :
    ∑ r : Fin m, fiberCount c A r = A.card := by
  have h1 := Finset.sum_card_fiberwise_eq_card_filter A Finset.univ
    (fun x : Σ r : Fin m, Fin (c r) => x.fst)
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
  exact h1

private theorem fiberCount_erase {m : ℕ} (c : Fin m → ℕ)
    (C : Finset (Σ r : Fin m, Fin (c r))) (x : Σ r : Fin m, Fin (c r)) (hx : x ∈ C) :
    fiberCount c (C.erase x) =
      Function.update (fiberCount c C) x.fst (fiberCount c C x.fst - 1) := by
  funext r
  by_cases hr : r = x.fst
  · rw [hr, Function.update_self]
    have hfilt : (C.erase x).filter (fun y => y.fst = x.fst) =
        (C.filter (fun y => y.fst = x.fst)).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    simp only [fiberCount, hfilt]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  · rw [Function.update_of_ne hr]
    have hfilt : (C.erase x).filter (fun y => y.fst = r) = C.filter (fun y => y.fst = r) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyC⟩, hyr⟩
        exact ⟨hyC, hyr⟩
      · rintro ⟨hyC, hyr⟩
        exact ⟨⟨fun hyx => hr (hyr.symm.trans (congrArg Sigma.fst hyx)), hyC⟩, hyr⟩
    simp only [fiberCount, hfilt]

private theorem exists_finset_with_fiberCount {m : ℕ} (c a : Fin m → ℕ) (ha : ∀ r, a r ≤ c r) :
    ∃ A : Finset (Σ r : Fin m, Fin (c r)), fiberCount c A = a := by
  let A : Finset (Σ r : Fin m, Fin (c r)) := Finset.univ.filter fun x => x.snd.val < a x.fst
  refine ⟨A, ?_⟩
  funext r
  simp only [fiberCount, A]
  have hfilt : (Finset.univ.filter fun x : Σ r : Fin m, Fin (c r) => x.snd.val < a x.fst).filter
      (fun x => x.fst = r) =
      (Finset.univ.filter fun i : Fin (c r) => i.val < a r).map
        ⟨fun i => ⟨r, i⟩, fun _ _ h => by injection h⟩ := by
    ext ⟨r', i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, h⟩
      have hr' : r' = r := (congrArg Sigma.fst h).symm
      subst hr'
      have hji : j = i := eq_of_heq (Sigma.mk.inj_iff.mp h).right
      subst hji
      exact ⟨hj, rfl⟩
  rw [hfilt, Finset.card_map]
  have himg : (Finset.univ.filter fun i : Fin (c r) => i.val < a r) =
      (Finset.range (a r)).attach.map
        ⟨fun k => ⟨k.val, lt_of_lt_of_le (Finset.mem_range.mp k.property) (ha r)⟩,
          fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i.val, hi, rfl⟩
    · rintro ⟨k, hk, hki⟩
      rw [← hki]
      exact hk
  rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Binomial-ratio step converting a fiber-count recurrence on `w` into vanishing of the
inclusion-matrix boundary sum on `v A = (∏ choose(c r, cnt A r))⁻¹ * w(cnt A)`. -/
private theorem binomial_block_weight_step {m dx : ℕ} (c : Fin m → ℕ) (hc : ∀ r, c r < p)
    (w : (Fin m → ℕ) → ZMod p)
    (hw : ∀ a' : Fin m → ℕ, (∀ r, a' r ≤ c r) → ∑ r : Fin m, a' r = dx + 1 →
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => 1 ≤ a' r),
        ((c r + 1 - a' r : ℕ) : ZMod p) * w (Function.update a' r (a' r - 1)) = 0)
    (C : Finset (Σ r : Fin m, Fin (c r))) (hCcard : C.card = dx + 1) :
    ∑ x ∈ C,
      (∏ r : Fin m, ((c r).choose (fiberCount c (C.erase x) r) : ZMod p))⁻¹ *
        w (fiberCount c (C.erase x)) = 0 := by
  let a' := fiberCount c C
  have ha'_le : ∀ r, a' r ≤ c r := fiberCount_le c C
  have ha'_sum : ∑ r : Fin m, a' r = dx + 1 := (sum_fiberCount c C).trans hCcard
  -- Group the sum over `x ∈ C` by fiber `r = x.fst`.
  have hfib : ∑ x ∈ C,
        (∏ r : Fin m, ((c r).choose (fiberCount c (C.erase x) r) : ZMod p))⁻¹ *
          w (fiberCount c (C.erase x)) =
      ∑ r : Fin m, ∑ x ∈ C.filter (fun x => x.fst = r),
        (∏ r' : Fin m, ((c r').choose (fiberCount c (C.erase x) r') : ZMod p))⁻¹ *
          w (fiberCount c (C.erase x)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfib]
  -- Evaluate each fiber sum using `a' r * C(c r, a' r) = (c r + 1 - a' r) * C(c r, a' r - 1)`.
  have hinner : ∀ r : Fin m,
      ∑ x ∈ C.filter (fun x => x.fst = r),
        (∏ r' : Fin m, ((c r').choose (fiberCount c (C.erase x) r') : ZMod p))⁻¹ *
          w (fiberCount c (C.erase x)) =
      if 1 ≤ a' r then
        (∏ r' : Fin m, ((c r').choose (a' r') : ZMod p))⁻¹ *
          (((c r + 1 - a' r : ℕ) : ZMod p) * w (Function.update a' r (a' r - 1)))
      else 0 := by
    intro r
    by_cases h1 : 1 ≤ a' r
    · rw [ite_eq_left h1]
      have hconst : ∀ x ∈ C.filter (fun x => x.fst = r),
          (∏ r' : Fin m, ((c r').choose (fiberCount c (C.erase x) r') : ZMod p))⁻¹ *
            w (fiberCount c (C.erase x)) =
            (∏ r' : Fin m, ((c r').choose (Function.update a' r (a' r - 1) r') : ZMod p))⁻¹ *
              w (Function.update a' r (a' r - 1)) := by
        intro x hx
        have hxC := (Finset.mem_filter.mp hx).left
        have hxr := (Finset.mem_filter.mp hx).right
        simp only [fiberCount_erase c C x hxC, hxr, a']
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      change (a' r : ZMod p) * _ = _
      have hratio : (a' r : ZMod p) *
          (∏ r' : Fin m, ((c r').choose (Function.update a' r (a' r - 1) r') : ZMod p))⁻¹ =
          (∏ r' : Fin m, ((c r').choose (a' r') : ZMod p))⁻¹ *
            ((c r + 1 - a' r : ℕ) : ZMod p) := by
        have hprod_ne1 : (∏ r' : Fin m, ((c r').choose (a' r') : ZMod p)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r' _ => zmod_choose_ne_zero_of_lt p (hc r') (ha'_le r')
        have hprod_ne2 :
            (∏ r' : Fin m,
              ((c r').choose (Function.update a' r (a' r - 1) r') : ZMod p)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun r' _ => zmod_choose_ne_zero_of_lt p (hc r') ?_
          by_cases hrr' : r' = r
          · subst hrr'
            rw [Function.update_self]
            have := ha'_le r'
            omega
          · rw [Function.update_of_ne hrr']
            exact ha'_le r'
        have hbin : a' r * (c r).choose (a' r) = (c r + 1 - a' r) * (c r).choose (a' r - 1) := by
          have hle := ha'_le r
          have h2 := Nat.choose_succ_right_eq (c r) (a' r - 1)
          have hsub1 : a' r - 1 + 1 = a' r := by omega
          have hsub2 : c r - (a' r - 1) = c r + 1 - a' r := by omega
          rw [hsub1, hsub2] at h2
          linarith
        have hbinZ : (a' r : ZMod p) * ((c r).choose (a' r) : ZMod p) =
            ((c r + 1 - a' r : ℕ) : ZMod p) * ((c r).choose (a' r - 1) : ZMod p) := by
          have h := congrArg (Nat.cast (R := ZMod p)) hbin
          simpa only [Nat.cast_mul] using h
        have hprod_eq : (a' r : ZMod p) * (∏ r' : Fin m, ((c r').choose (a' r') : ZMod p)) =
            ((c r + 1 - a' r : ℕ) : ZMod p) *
              (∏ r' : Fin m,
                ((c r').choose (Function.update a' r (a' r - 1) r') : ZMod p)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          have herase : ∏ r' ∈ Finset.univ.erase r,
                ((c r').choose (Function.update a' r (a' r - 1) r') : ZMod p) =
              ∏ r' ∈ Finset.univ.erase r, ((c r').choose (a' r') : ZMod p) := by
            refine Finset.prod_congr rfl fun r' hr' => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
          rw [herase, Function.update_self, ← mul_assoc, hbinZ, mul_assoc]
        rw [mul_comm (∏ r' : Fin m, ((c r').choose (a' r') : ZMod p))⁻¹]
        field_simp [hprod_ne1, hprod_ne2]
        exact hprod_eq.trans (mul_comm _ _)
      rw [← mul_assoc, hratio, mul_assoc]
    · rw [ite_eq_right h1]
      have hempty : C.filter (fun x => x.fst = r) = ∅ := by
        apply Finset.card_eq_zero.mp
        change a' r = 0
        omega
      rw [hempty, Finset.sum_empty]
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum, hw a' ha'_le ha'_sum, mul_zero]

private theorem binomial_block_lift_injective {m dx : ℕ} (c : Fin m → ℕ) (hc : ∀ r, c r < p)
    (hdx : dx + 1 < p) (hsum : 2 * dx < ∑ r : Fin m, c r) (w : (Fin m → ℕ) → ZMod p)
    (hw : ∀ a' : Fin m → ℕ, (∀ r, a' r ≤ c r) → ∑ r : Fin m, a' r = dx + 1 →
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => 1 ≤ a' r),
        ((c r + 1 - a' r : ℕ) : ZMod p) * w (Function.update a' r (a' r - 1)) = 0) :
    ∀ a : Fin m → ℕ, (∀ r, a r ≤ c r) → ∑ r : Fin m, a r = dx → w a = 0 := by
  let α := Σ r : Fin m, Fin (c r)
  let v : Finset α → ZMod p := fun A =>
    (∏ r : Fin m, ((c r).choose (fiberCount c A r) : ZMod p))⁻¹ * w (fiberCount c A)
  -- Translate the recurrence on `w` into the `powersetCard` inclusion-matrix kernel condition.
  have hv_pow : ∀ B ∈ (Finset.univ : Finset α).powersetCard (dx + 1),
      ∑ A ∈ B.powersetCard dx, v A = 0 := by
    intro B hB
    have hBcard : B.card = dx + 1 := (Finset.mem_powersetCard.mp hB).right
    have hsplit : ∑ A ∈ B.powersetCard dx, v A = ∑ x ∈ B, v (B.erase x) := by
      have h1 := sum_sum_powersetCard_erase v dx B
      rw [hBcard, Nat.add_sub_cancel_left, one_smul] at h1
      refine h1.symm.trans (Finset.sum_congr rfl fun x hx => ?_)
      have hcard : (B.erase x).card = dx := by
        rw [Finset.card_erase_of_mem hx, hBcard]
        rfl
      rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
    rw [hsplit]
    exact binomial_block_weight_step p c hc w hw B hBcard
  -- Apply inclusion-matrix injectivity over `ZMod p`.
  have hcardα : 2 * dx + 1 ≤ Fintype.card α := by
    simp only [α, Fintype.card_sigma, Fintype.card_fin]
    omega
  have hv0 : ∀ A ∈ (Finset.univ : Finset α).powersetCard dx, v A = 0 :=
    eq_zero_of_sum_powersetCard_eq_zero (Nat.le_succ dx)
      (by
        rw [Finset.card_univ]
        omega)
      (fun j hj hjle h0 => by
        have hle := Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff j p).mp h0)
        omega)
      hv_pow
  -- Realize any count vector `a` as `fiberCount c A` and cancel the invertible binomial product.
  intro a ha ha_sum
  rcases exists_finset_with_fiberCount c a ha with ⟨A, hcntA⟩
  have hAcard : A.card = dx := by
    rw [← sum_fiberCount c A, hcntA, ha_sum]
  have hvA : v A = 0 := hv0 A (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩)
  simp only [v, hcntA] at hvA
  have hprod_ne : (∏ r : Fin m, ((c r).choose (a r) : ZMod p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => zmod_choose_ne_zero_of_lt p (hc r) (ha r)
  rcases mul_eq_zero.mp hvA with hinv | hwa
  · exact absurd hinv (inv_ne_zero hprod_ne)
  · exact hwa

end BinomialBlockLift

section RichmanLift

variable (p : ℕ) [Fact p.Prime]

private noncomputable def richmanLift (m : ℕ) :
    MvPolynomial (Fin (2 * m)) (ZMod p) →ₐ[ZMod p]
      MvPolynomial (Fin (2 * m)) (Polynomial (ZMod p)) :=
  MvPolynomial.aeval fun j =>
    if hlt : j.val < m then MvPolynomial.X j
    else MvPolynomial.X j +
      MvPolynomial.C Polynomial.X * MvPolynomial.X (richmanX ⟨j.val - m, by omega⟩)

private theorem richmanLift_eval (m : ℕ) (t : ZMod p) (f : MvPolynomial (Fin (2 * m)) (ZMod p)) :
    MvPolynomial.map (Polynomial.evalRingHom t) (richmanLift p m f) =
      polyAct (richmanRep p m) (Multiplicative.ofAdd t) f := by
  have hhom : (MvPolynomial.map (Polynomial.evalRingHom t)).comp (richmanLift p m).toRingHom =
      (polyAct (richmanRep p m) (Multiplicative.ofAdd t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, richmanLift,
        MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p))
          (MvPolynomial (Fin (2 * m)) (Polynomial (ZMod p))) r,
        MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq, MvPolynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, richmanLift,
        MvPolynomial.aeval_X]
      by_cases hlt : j.val < m
      · rw [dite_eq_left hlt, MvPolynomial.map_X]
        have hj : j = richmanX ⟨j.val, hlt⟩ := Fin.ext rfl
        conv_rhs => rw [hj]
        exact (polyAct_richmanRep_X p (Multiplicative.ofAdd t) ⟨j.val, hlt⟩).left.symm
      · rw [dite_eq_right hlt, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
          MvPolynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
        let r : Fin m := ⟨j.val - m, by omega⟩
        have hj : j = richmanY r := eq_richmanY_of_not_lt hlt
        conv_rhs => rw [hj]
        have hact0 := (polyAct_richmanRep_X p (Multiplicative.ofAdd t) r).right
        rw [hact0, toAdd_ofAdd, ← hj]
  exact RingHom.congr_fun hhom f

private theorem richmanLift_monomial_coeff {m : ℕ} (c a' : Fin m → ℕ) (ha' : ∀ r, a' r ≤ c r)
    (β : Fin (2 * m) →₀ ℕ) :
    (richmanLift p m (MvPolynomial.monomial β (1 : ZMod p))).coeff (richmanMonom c a') =
      if (∀ r : Fin m, β (richmanX r) + β (richmanY r) = c r ∧ β (richmanX r) ≤ a' r) then
        Polynomial.C (∏ r : Fin m,
            ((β (richmanY r)).choose (a' r - β (richmanX r)) : ZMod p)) *
          Polynomial.X ^ (∑ r : Fin m, (a' r - β (richmanX r)))
      else 0 := by
  -- Factor `monomial β 1` into `x`-powers and `y`-powers and expand each lifted `y_r`-power.
  have hsplit_mon : MvPolynomial.monomial β (1 : ZMod p) =
      (∏ r : Fin m, (MvPolynomial.X (richmanX r) : MvPolynomial (Fin (2 * m)) (ZMod p)) ^
        β (richmanX r)) *
      (∏ r : Fin m, (MvPolynomial.X (richmanY r) : MvPolynomial (Fin (2 * m)) (ZMod p)) ^
        β (richmanY r)) := by
    have hprod_fin : MvPolynomial.monomial β (1 : ZMod p) =
        ∏ j : Fin (2 * m), MvPolynomial.X j ^ β j := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hprod_fin, ← Fintype.prod_equiv (richmanSplitEquiv m)
      (fun s => MvPolynomial.X (richmanSplitEquiv m s) ^ β (richmanSplitEquiv m s))
      (fun j => MvPolynomial.X j ^ β j) (fun _ => rfl), Fintype.prod_sum_type]
    rfl
  rw [hsplit_mon, map_mul, map_prod, map_prod]
  have hΦX : ∀ r : Fin m, richmanLift p m (MvPolynomial.X (richmanX r) ^ β (richmanX r)) =
      MvPolynomial.X (richmanX r) ^ β (richmanX r) := by
    intro r
    rw [map_pow]
    simp only [richmanLift, MvPolynomial.aeval_X, richmanX, r.isLt, ↓reduceDIte]
  have hΦY : ∀ r : Fin m, richmanLift p m (MvPolynomial.X (richmanY r) ^ β (richmanY r)) =
      ∑ k ∈ Finset.range (β (richmanY r) + 1),
        MvPolynomial.C (Polynomial.C ((β (richmanY r)).choose k : ZMod p) * Polynomial.X ^ k) *
          (MvPolynomial.X (richmanX r) ^ k *
            MvPolynomial.X (richmanY r) ^ (β (richmanY r) - k)) := by
    intro r
    rw [map_pow]
    have hnot : ¬ (m + r.val < m) := by omega
    have hsub : (⟨m + r.val - m, by omega⟩ : Fin m) = r := Fin.ext (by simp)
    simp only [richmanLift, MvPolynomial.aeval_X, richmanY, hnot, ↓reduceDIte, hsub]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, map_mul, ← MvPolynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    ring
  simp_rw [hΦX, hΦY]
  rw [Finset.prod_univ_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  -- Identify the coefficient of `richmanMonom c a'` in each multi-index summand `k`.
  have hterm : ∀ k ∈ Fintype.piFinset (fun r : Fin m => Finset.range (β (richmanY r) + 1)),
      ((∏ r : Fin m, MvPolynomial.X (richmanX r) ^ β (richmanX r)) *
        ∏ r : Fin m,
          MvPolynomial.C (Polynomial.C ((β (richmanY r)).choose (k r) : ZMod p) *
              Polynomial.X ^ (k r)) *
            (MvPolynomial.X (richmanX r) ^ k r *
              MvPolynomial.X (richmanY r) ^ (β (richmanY r) - k r))).coeff (richmanMonom c a') =
      if (∀ r : Fin m, β (richmanX r) + k r = a' r ∧
          β (richmanY r) - k r = c r - a' r) then
        Polynomial.C (∏ r : Fin m, ((β (richmanY r)).choose (k r) : ZMod p)) *
          Polynomial.X ^ (∑ r : Fin m, k r)
      else 0 := by
    intro k _
    let μk : Fin (2 * m) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun j =>
        if hlt : j.val < m then β (richmanX ⟨j.val, hlt⟩) + k ⟨j.val, hlt⟩
        else β (richmanY ⟨j.val - m, by omega⟩) - k ⟨j.val - m, by omega⟩
    have hμk_X : ∀ r : Fin m, μk (richmanX r) = β (richmanX r) + k r := fun r => by
      simp only [μk, richmanX, Finsupp.coe_equivFunOnFinite_symm, r.isLt, ↓reduceDIte]
    have hμk_Y : ∀ r : Fin m, μk (richmanY r) = β (richmanY r) - k r := fun r => by
      have hnot : ¬ (m + r.val < m) := by omega
      have hsub : (⟨m + r.val - m, by omega⟩ : Fin m) = r := Fin.ext (by simp)
      have hval : (richmanY r).val = m + r.val := rfl
      simp only [μk, Finsupp.coe_equivFunOnFinite_symm, hval, hnot, ↓reduceDIte, hsub]
    have hprod_mon : (∏ r : Fin m, MvPolynomial.X (richmanX r) ^ β (richmanX r)) *
        ∏ r : Fin m,
          MvPolynomial.C (Polynomial.C ((β (richmanY r)).choose (k r) : ZMod p) *
              Polynomial.X ^ (k r)) *
            (MvPolynomial.X (richmanX r) ^ k r *
              MvPolynomial.X (richmanY r) ^ (β (richmanY r) - k r)) =
        MvPolynomial.monomial μk
          (Polynomial.C (∏ r : Fin m, ((β (richmanY r)).choose (k r) : ZMod p)) *
            Polynomial.X ^ (∑ r : Fin m, k r)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      have hrearr : (∏ r : Fin m, MvPolynomial.X (richmanX r) ^ β (richmanX r)) *
          (MvPolynomial.C (Polynomial.C (∏ r : Fin m, ((β (richmanY r)).choose (k r) : ZMod p)) *
              Polynomial.X ^ (∑ r : Fin m, k r)) *
            ((∏ r : Fin m, MvPolynomial.X (richmanX r) ^ k r) *
              ∏ r : Fin m, MvPolynomial.X (richmanY r) ^ (β (richmanY r) - k r))) =
          MvPolynomial.C (Polynomial.C (∏ r : Fin m, ((β (richmanY r)).choose (k r) : ZMod p)) *
              Polynomial.X ^ (∑ r : Fin m, k r)) *
            ((∏ r : Fin m, MvPolynomial.X (richmanX r) ^ (β (richmanX r) + k r)) *
              ∏ r : Fin m, MvPolynomial.X (richmanY r) ^ (β (richmanY r) - k r)) := by
        simp_rw [pow_add, Finset.prod_mul_distrib]
        ring
      rw [hrearr, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
      rw [← Fintype.prod_equiv (richmanSplitEquiv m)
        (fun s => MvPolynomial.X (richmanSplitEquiv m s) ^ μk (richmanSplitEquiv m s))
        (fun j => MvPolynomial.X j ^ μk j) (fun _ => rfl), Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        change _ = MvPolynomial.X (richmanX r) ^ μk (richmanX r)
        rw [hμk_X]
      · refine Finset.prod_congr rfl fun r _ => ?_
        change _ = MvPolynomial.X (richmanY r) ^ μk (richmanY r)
        rw [hμk_Y]
    rw [hprod_mon, MvPolynomial.coeff_monomial]
    have hiff : μk = richmanMonom c a' ↔
        ∀ r : Fin m, β (richmanX r) + k r = a' r ∧ β (richmanY r) - k r = c r - a' r := by
      constructor
      · intro heq r
        have hx := congrArg (fun f : Fin (2 * m) →₀ ℕ => f (richmanX r)) heq
        have hy := congrArg (fun f : Fin (2 * m) →₀ ℕ => f (richmanY r)) heq
        rw [hμk_X, richmanMonom_X] at hx
        rw [hμk_Y, richmanMonom_Y] at hy
        exact ⟨hx, hy⟩
      · intro hall
        ext j
        by_cases hlt : j.val < m
        · have h1 := (hall ⟨j.val, hlt⟩).left
          simp only [μk, richmanMonom, Finsupp.coe_equivFunOnFinite_symm, hlt, ↓reduceDIte]
          exact h1
        · have h1 := (hall ⟨j.val - m, by omega⟩).right
          simp only [μk, richmanMonom, Finsupp.coe_equivFunOnFinite_symm, hlt, ↓reduceDIte]
          exact h1
    rw [if_congr (eq_comm.trans hiff) rfl rfl]
  -- At most one multi-index `k₀ r = a' r - β (richmanX r)` matches `richmanMonom c a'`.
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : ∀ r : Fin m, β (richmanX r) + β (richmanY r) = c r ∧ β (richmanX r) ≤ a' r
  · rw [ite_eq_left hcond]
    let k₀ : Fin m → ℕ := fun r => a' r - β (richmanX r)
    have hk₀_mem : k₀ ∈ Fintype.piFinset (fun r : Fin m => Finset.range (β (richmanY r) + 1)) := by
      rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_range]
      have h1 := (hcond r).left
      have h2 := (hcond r).right
      have h3 := ha' r
      dsimp only [k₀]
      omega
    rw [Finset.sum_eq_single k₀]
    · have hmatch : ∀ r : Fin m, β (richmanX r) + k₀ r = a' r ∧
          β (richmanY r) - k₀ r = c r - a' r := by
        intro r
        have h1 := (hcond r).left
        have h2 := (hcond r).right
        have h3 := ha' r
        dsimp only [k₀]
        omega
      rw [ite_eq_left hmatch]
    · intro k _ hne
      refine ite_eq_right fun hmatch => hne ?_
      funext r
      have h1 := (hmatch r).left
      have h2 := (hcond r).right
      dsimp only [k₀]
      omega
    · intro hnot
      exact absurd hk₀_mem hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun k hk => ?_
    refine ite_eq_right fun hmatch => hcond fun r => ?_
    have hklt : k r < β (richmanY r) + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk r)
    have h1 := (hmatch r).left
    have h2 := (hmatch r).right
    have h3 := ha' r
    omega

private theorem richmanLift_coeff_expand {m : ℕ} (h : MvPolynomial (Fin (2 * m)) (ZMod p))
    (μ : Fin (2 * m) →₀ ℕ) :
    (richmanLift p m h).coeff μ =
      ∑ β ∈ h.support,
        Polynomial.C (h.coeff β) *
          (richmanLift p m (MvPolynomial.monomial β (1 : ZMod p))).coeff μ := by
  conv_lhs => rw [h.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hsmul : MvPolynomial.monomial β (h.coeff β) =
      MvPolynomial.C (h.coeff β) * MvPolynomial.monomial β (1 : ZMod p) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_mul]
  have hC : richmanLift p m (MvPolynomial.C (h.coeff β)) =
      MvPolynomial.C (Polynomial.C (h.coeff β)) := by
    simp only [richmanLift, MvPolynomial.aeval_C]
    rfl
  rw [hC, MvPolynomial.coeff_C_mul]

/-- For a `richmanRep p m`-invariant `h` and a monomial with total `x`-degree `< p`, the lifted
univariate polynomial `(richmanLift p m h).coeff (richmanMonom c a')` is constant. -/
private theorem richmanLift_coeff_eq_const_of_invariant {m dx : ℕ} (hdx : dx + 1 < p)
    {h : MvPolynomial (Fin (2 * m)) (ZMod p)} (hh : h ∈ invariantSubalgebra (richmanRep p m))
    (c a' : Fin m → ℕ) (ha' : ∀ r, a' r ≤ c r) (ha'_sum : ∑ r : Fin m, a' r = dx + 1) :
    (richmanLift p m h).coeff (richmanMonom c a') - Polynomial.C (h.coeff (richmanMonom c a')) =
      0 := by
  let P : Polynomial (ZMod p) :=
    (richmanLift p m h).coeff (richmanMonom c a') - Polynomial.C (h.coeff (richmanMonom c a'))
  -- `P` vanishes at every `t : ZMod p` because `h` is `richmanRep p m`-invariant.
  have hP_eval : ∀ t : ZMod p, P.eval t = 0 := by
    intro t
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C]
    have h1 : ((richmanLift p m h).coeff (richmanMonom c a')).eval t =
        (MvPolynomial.map (Polynomial.evalRingHom t) (richmanLift p m h)).coeff
          (richmanMonom c a') := by
      rw [MvPolynomial.coeff_map, Polynomial.coe_evalRingHom]
    rw [h1, richmanLift_eval p m t h,
      (mem_invariantSubalgebra_iff _ h).mp hh (Multiplicative.ofAdd t), sub_self]
  -- `P` has degree at most `dx + 1 < p = |ZMod p|`, forcing `P = 0`.
  have hP_deg : P.natDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have hle_deg : P.natDegree ≤ dx + 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hk0 : k ≠ 0 := by omega
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hk0, sub_zero]
      rw [richmanLift_coeff_expand]
      change (Polynomial.lcoeff (ZMod p) k) _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      rw [richmanLift_monomial_coeff p c a' ha' β]
      split_ifs with hcond
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hsum_le : ∑ r : Fin m, (a' r - β (richmanX r)) ≤ dx + 1 := by
          calc ∑ r : Fin m, (a' r - β (richmanX r))
              ≤ ∑ r : Fin m, a' r := Finset.sum_le_sum fun r _ => Nat.sub_le _ _
            _ = dx + 1 := ha'_sum
        rw [ite_eq_right (by omega), mul_zero, mul_zero]
      · rw [Polynomial.coeff_zero, mul_zero]
    omega
  by_contra hne
  have hroots : Fintype.card (ZMod p) ≤ P.roots.card := by
    have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ P.roots := fun t _ =>
      (Polynomial.mem_roots hne).mpr (hP_eval t)
    have hle := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    simpa only [Finset.card_val, Finset.card_univ] using hle
  have hbound := Polynomial.card_roots' P
  omega

/-- Extraction of the `T^1`-coefficient of `(richmanLift p m h).coeff (richmanMonom c a')`. -/
private theorem richmanLift_coeff_one_eq_sum {m : ℕ}
    (h : MvPolynomial (Fin (2 * m)) (ZMod p)) (c a' : Fin m → ℕ) (ha' : ∀ r, a' r ≤ c r) :
    ((richmanLift p m h).coeff (richmanMonom c a')).coeff 1 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => 1 ≤ a' r),
        ((c r + 1 - a' r : ℕ) : ZMod p) *
          h.coeff (richmanMonom c (Function.update a' r (a' r - 1))) := by
  rw [richmanLift_coeff_expand]
  have hsum_c1 : (∑ β ∈ h.support,
      Polynomial.C (h.coeff β) * (richmanLift p m (MvPolynomial.monomial β (1 : ZMod p))).coeff
        (richmanMonom c a')).coeff 1 =
      ∑ β ∈ h.support,
        h.coeff β * ((richmanLift p m (MvPolynomial.monomial β (1 : ZMod p))).coeff
          (richmanMonom c a')).coeff 1 := by
    change (Polynomial.lcoeff (ZMod p) 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  rw [hsum_c1]
  -- A monomial `β` contributes to the `T^1`-coefficient iff it differs from `a'` by `-1` once.
  have hterm1 : ∀ β ∈ h.support,
      h.coeff β * ((richmanLift p m (MvPolynomial.monomial β (1 : ZMod p))).coeff
        (richmanMonom c a')).coeff 1 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => 1 ≤ a' r),
        if β = richmanMonom c (Function.update a' r (a' r - 1)) then
          ((c r + 1 - a' r : ℕ) : ZMod p) *
            h.coeff (richmanMonom c (Function.update a' r (a' r - 1)))
        else 0 := by
    intro β _
    rw [richmanLift_monomial_coeff p c a' ha' β]
    by_cases hcond : ∀ r : Fin m, β (richmanX r) + β (richmanY r) = c r ∧ β (richmanX r) ≤ a' r
    · rw [ite_eq_left hcond, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsum1 : ∑ r : Fin m, (a' r - β (richmanX r)) = 1
      · rw [ite_eq_left hsum1.symm, mul_one]
        have hex : ∃ r₀ : Fin m, a' r₀ - β (richmanX r₀) = 1 ∧
            ∀ r : Fin m, r ≠ r₀ → a' r - β (richmanX r) = 0 := by
          have hex0 : ∃ r₀ : Fin m, 0 < a' r₀ - β (richmanX r₀) := by
            by_contra h0
            push Not at h0
            have hzs : ∑ r : Fin m, (a' r - β (richmanX r)) = 0 :=
              Finset.sum_eq_zero fun r _ => Nat.le_zero.mp (h0 r)
            omega
          rcases hex0 with ⟨r₀, hr₀⟩
          refine ⟨r₀, ?_, ?_⟩
          · have hle := Finset.single_le_sum (f := fun r => a' r - β (richmanX r))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
            omega
          · intro r hne
            have hpair := Finset.add_le_sum (f := fun r => a' r - β (richmanX r))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀) (Finset.mem_univ r) hne.symm
            omega
        rcases hex with ⟨r₀, hr₀, hrest⟩
        have hr₀_ge : 1 ≤ a' r₀ := by omega
        have hβ_eq : β = richmanMonom c (Function.update a' r₀ (a' r₀ - 1)) := by
          ext j
          by_cases hlt : j.val < m
          · let r : Fin m := ⟨j.val, hlt⟩
            have hj : j = richmanX r := Fin.ext rfl
            rw [hj, richmanMonom_X]
            by_cases hrr : r = r₀
            · rw [hrr, Function.update_self]
              have := (hcond r₀).right
              omega
            · rw [Function.update_of_ne hrr]
              have := hrest r hrr
              have := (hcond r).right
              omega
          · let r : Fin m := ⟨j.val - m, by omega⟩
            have hj : j = richmanY r := eq_richmanY_of_not_lt hlt
            rw [hj, richmanMonom_Y]
            by_cases hrr : r = r₀
            · rw [hrr, Function.update_self]
              have := (hcond r₀).left
              have := (hcond r₀).right
              have := ha' r₀
              omega
            · rw [Function.update_of_ne hrr]
              have := hrest r hrr
              have := (hcond r).left
              have := (hcond r).right
              omega
        symm
        rw [Finset.sum_eq_single r₀]
        · rw [ite_eq_left hβ_eq]
          have hprod : (∏ r : Fin m,
              ((β (richmanY r)).choose (a' r - β (richmanX r)) : ZMod p)) =
              ((c r₀ + 1 - a' r₀ : ℕ) : ZMod p) := by
            rw [Finset.prod_eq_single r₀]
            · rw [hr₀, Nat.choose_one_right]
              have hY : β (richmanY r₀) = c r₀ + 1 - a' r₀ := by
                have := (hcond r₀).left
                have := (hcond r₀).right
                have := ha' r₀
                omega
              rw [hY]
            · intro r _ hne
              rw [hrest r hne, Nat.choose_zero_right, Nat.cast_one]
            · intro hnot
              exact absurd (Finset.mem_univ r₀) hnot
          rw [hprod, hβ_eq, mul_comm]
        · intro r hr hne
          have hlt1 : 1 ≤ a' r := (Finset.mem_filter.mp hr).right
          refine ite_eq_right fun heq => hne ?_
          have hx := congrArg (fun f : Fin (2 * m) →₀ ℕ => f (richmanX r))
            (hβ_eq.symm.trans heq)
          rw [richmanMonom_X, richmanMonom_X, Function.update_of_ne hne,
            Function.update_self] at hx
          omega
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_ge⟩) hnot
      · rw [ite_eq_right (Ne.symm hsum1), mul_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ a' r := (Finset.mem_filter.mp hr).right
        refine ite_eq_right fun hβ_eq => hsum1 ?_
        have hterm_r : ∀ r' : Fin m, a' r' - β (richmanX r') = if r' = r then 1 else 0 := by
          intro r'
          rw [hβ_eq, richmanMonom_X]
          by_cases hrr' : r' = r
          · subst hrr'
            rw [Function.update_self, ite_eq_left rfl]
            omega
          · rw [Function.update_of_ne hrr', ite_eq_right hrr', Nat.sub_self]
        simp_rw [hterm_r]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [ite_eq_right hcond, Polynomial.coeff_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ a' r := (Finset.mem_filter.mp hr).right
      refine ite_eq_right fun hβ_eq => hcond fun r' => ?_
      rw [hβ_eq, richmanMonom_X, richmanMonom_Y]
      by_cases hrr' : r' = r
      · subst hrr'
        rw [Function.update_self]
        have := ha' r'
        omega
      · rw [Function.update_of_ne hrr']
        have := ha' r'
        omega
  -- Swap the order of summation and collapse the inner sum over `β ∈ h.support`.
  rw [Finset.sum_congr rfl hterm1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hmem : richmanMonom c (Function.update a' r (a' r - 1)) ∈ h.support
  · rw [Finset.sum_eq_single (richmanMonom c (Function.update a' r (a' r - 1)))]
    · rw [ite_eq_left rfl]
    · intro β _ hne
      exact ite_eq_right hne
    · intro hnot
      exact absurd hmem hnot
  · have h0 : h.coeff (richmanMonom c (Function.update a' r (a' r - 1))) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    split_ifs with heq
    · exact absurd (heq ▸ hβ) hmem
    · rfl

/-- Key modular degree constraint for Richman's representation: in any `richmanRep p m`-invariant
`h`, every monomial `α ∈ h.support` with pair degrees `< p` and total `x`-degree `< p - 1` has
total `y`-degree at most its total `x`-degree. -/
theorem richman_invariant_ydeg_le_xdeg {m : ℕ}
    {h : MvPolynomial (Fin (2 * m)) (ZMod p)} (hh : h ∈ invariantSubalgebra (richmanRep p m))
    {α : Fin (2 * m) →₀ ℕ} (hα : α ∈ h.support)
    (hc : ∀ r : Fin m, α (richmanX r) + α (richmanY r) < p)
    (hdx : ∑ r : Fin m, α (richmanX r) < p - 1) :
    ∑ r : Fin m, α (richmanY r) ≤ ∑ r : Fin m, α (richmanX r) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hgt
  push Not at hgt
  let c : Fin m → ℕ := fun r => α (richmanX r) + α (richmanY r)
  let dx : ℕ := ∑ r : Fin m, α (richmanX r)
  have hsum_gt : 2 * dx < ∑ r : Fin m, c r := by
    have hcsum : ∑ r : Fin m, c r = dx + ∑ r : Fin m, α (richmanY r) := by
      simp only [c, dx, Finset.sum_add_distrib]
    omega
  -- Extract the vanishing `T^1`-coefficient recurrence for every `(dx + 1)`-level vector `a'`.
  have hw : ∀ a' : Fin m → ℕ, (∀ r, a' r ≤ c r) → ∑ r : Fin m, a' r = dx + 1 →
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => 1 ≤ a' r),
        ((c r + 1 - a' r : ℕ) : ZMod p) *
          h.coeff (richmanMonom c (Function.update a' r (a' r - 1))) = 0 := by
    intro a' ha' ha'_sum
    have hP0 := richmanLift_coeff_eq_const_of_invariant p (by omega) hh c a' ha' ha'_sum
    have hcoeff1 : ((richmanLift p m h).coeff (richmanMonom c a') -
        Polynomial.C (h.coeff (richmanMonom c a'))).coeff 1 = 0 := by
      rw [hP0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right one_ne_zero, sub_zero,
      richmanLift_coeff_one_eq_sum p h c a' ha'] at hcoeff1
    exact hcoeff1
  -- Injectivity of the binomial block lift forces `h.coeff α = 0`, contradicting `α ∈ h.support`.
  have hzero_w := binomial_block_lift_injective p c hc (by omega) hsum_gt
    (fun a => h.coeff (richmanMonom c a)) hw (fun r => α (richmanX r))
    (fun r => Nat.le_add_right _ _) rfl
  have hα_eq : richmanMonom c (fun r => α (richmanX r)) = α := by
    ext j
    by_cases hlt : j.val < m
    · have hj : j = richmanX ⟨j.val, hlt⟩ := Fin.ext rfl
      rw [hj, richmanMonom_X]
    · have hj : j = richmanY ⟨j.val - m, by omega⟩ := eq_richmanY_of_not_lt hlt
      rw [hj, richmanMonom_Y]
      simp only [c]
      omega
  rw [hα_eq] at hzero_w
  exact MvPolynomial.mem_support_iff.mp hα hzero_w

end RichmanLift

end Cslib.Algebra.InvariantTheory
