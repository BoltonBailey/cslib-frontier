/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, real Birkhoff polynomial interpolation)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

/-!
# Homogeneous Uniqueness for Real Birkhoff Interpolation

This module proves homogeneous uniqueness (`f = 0`) for real Birkhoff (lacunary) polynomial
interpolation on arbitrary `m × k` binary incidence matrices `E : Fin m → Fin k → Bool` at strictly
increasing real nodes `x : Fin m → ℝ`, as an intermediate step toward Tassa's Birkhoff hierarchical
secret-sharing characterization (#10772):

* **Pólya condition** (`PolyaCondition E`): for every `r < k`, the first `r + 1` columns contain
  at least `r + 1` true entries.
* **No supported odd sequences** (`NoSupportedOddSequences E`): every maximal contiguous run
  `j₁, …, j₂` in row `i` (`IsMaximalSequence E i j₁ j₂`) with true entries strictly above-left and
  strictly below-left (`IsSupported E i j₁`) has even length `j₂ - j₁ + 1`.

Under these two conditions, any `f : ℝ[X]` of degree less than `k` annihilated by `E` at strictly
increasing real nodes `x` vanishes identically (`eq_zero_of_polya_no_supported_odd`).

## Scope

`eq_zero_of_polya_no_supported_odd` proves homogeneous uniqueness for arbitrary rectangular `m × k`
incidence matrices (with no squareness assumption `∑ E = k`). In the square case (`∑ E = k`),
homogeneous uniqueness implies unique solvability (order-poisedness), whereas for `∑ E > k`
existence fails in general; this module does not claim a registered cited order-poisedness
headline, serving instead as the real-interpolation step toward #10772.

The proof follows the classical Rolle-induction technique on derivative order `r = 0, …,
f.natDegree`, tracking real roots `A : Finset ℝ` of `derivative^[r] f` and active nodes
`B : Finset (Fin m)` carrying an extra unit of multiplicity beyond `blockLen E i r`. Each step
combines `A.card - 1` odd-multiplicity Rolle extrema `R` with `B.image x` and the column-`(r + 1)`
nodes `E₁` via `|A'| + |B'| = |B| + |R| + |E₁|`, using local-extremum parity and
`NoSupportedOddSequences` whenever a Rolle extremum lands on a supported block start.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Birkhoff.PolyaCondition`: the Pólya column-prefix count condition
  on `E`.
* `Cslib.ForMathlib.Polynomial.Birkhoff.IsMaximalSequence`: a maximal contiguous horizontal run of
  true entries.
* `Cslib.ForMathlib.Polynomial.Birkhoff.IsSupported`: presence of strictly above-left and
  below-left true entries.
* `Cslib.ForMathlib.Polynomial.Birkhoff.NoSupportedOddSequences`: every supported maximal sequence
  has even length.

## Main results

* `Cslib.ForMathlib.Polynomial.Birkhoff.eq_zero_of_polya_no_supported_odd`: homogeneous uniqueness
  for real Birkhoff interpolation under `PolyaCondition` and `NoSupportedOddSequences` (step toward
  #10772).

## References

Plain-prose credit for the Rolle-induction technique (no primary-source section or theorem locators
verified directly; not registered as a cited headline):

* G. Pólya, *Bemerkung zur Interpolation und zur Näherungstheorie der Balkenbiegung*, 1931.
* I. J. Schoenberg, *On Hermite–Birkhoff interpolation*, 1966.
* K. Atkinson and A. Sharma, *A partial characterization of poised Hermite–Birkhoff interpolation
  problems*, 1969.
-/

public section

open Polynomial Finset Filter Topology

namespace Cslib.ForMathlib.Polynomial.Birkhoff

/-! ### Incidence matrix predicates -/

/-- The Pólya condition for an `m × k` Birkhoff incidence matrix `E`: for every `r < k`, the first
`r + 1` columns contain at least `r + 1` prescribed entries. -/
@[expose] def PolyaCondition {m k : ℕ} (E : Fin m → Fin k → Bool) : Prop :=
  ∀ r < k, r + 1 ≤
    ((Finset.univ : Finset (Fin m × Fin k)).filter
      fun p => p.2.val ≤ r ∧ E p.1 p.2 = true).card

/-- Decidability of `PolyaCondition`. -/
instance instDecidablePolyaCondition {m k : ℕ} (E : Fin m → Fin k → Bool) :
    Decidable (PolyaCondition E) :=
  inferInstanceAs (Decidable (∀ r < k, _))

/-- A maximal contiguous horizontal run of `true` entries in row `i` spanning columns `j₁` through
`j₂` inclusive. -/
@[expose] def IsMaximalSequence {m k : ℕ} (E : Fin m → Fin k → Bool)
    (i : Fin m) (j₁ j₂ : Fin k) : Prop :=
  j₁ ≤ j₂ ∧
  (∀ j : Fin k, j₁ ≤ j → j ≤ j₂ → E i j = true) ∧
  (∀ hj : 0 < j₁.val, E i ⟨j₁.val - 1, by omega⟩ = false) ∧
  (∀ hj : j₂.val + 1 < k, E i ⟨j₂.val + 1, hj⟩ = false)

/-- Decidability of `IsMaximalSequence`. -/
instance instDecidableIsMaximalSequence {m k : ℕ} (E : Fin m → Fin k → Bool)
    (i : Fin m) (j₁ j₂ : Fin k) : Decidable (IsMaximalSequence E i j₁ j₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A sequence starting at `(i, j₁)` is *supported* if `E` has at least one `true` entry strictly
above-left (`i₁ < i, r₁ < j₁`) and at least one `true` entry strictly below-left
(`i < i₂, r₂ < j₁`). In particular, sequences starting in column `0` or in the first or last row
are never supported. -/
@[expose] def IsSupported {m k : ℕ} (E : Fin m → Fin k → Bool) (i : Fin m) (j₁ : Fin k) : Prop :=
  (∃ i₁ : Fin m, ∃ r₁ : Fin k, i₁ < i ∧ r₁ < j₁ ∧ E i₁ r₁ = true) ∧
  (∃ i₂ : Fin m, ∃ r₂ : Fin k, i < i₂ ∧ r₂ < j₁ ∧ E i₂ r₂ = true)

/-- Decidability of `IsSupported`. -/
instance instDecidableIsSupported {m k : ℕ} (E : Fin m → Fin k → Bool)
    (i : Fin m) (j₁ : Fin k) : Decidable (IsSupported E i j₁) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The Atkinson–Sharma regularity condition: every supported maximal sequence in `E` has even
length. -/
@[expose] def NoSupportedOddSequences {m k : ℕ} (E : Fin m → Fin k → Bool) : Prop :=
  ∀ (i : Fin m) (j₁ j₂ : Fin k),
    IsMaximalSequence E i j₁ j₂ → IsSupported E i j₁ → Even (j₂.val - j₁.val + 1)

/-- Decidability of `NoSupportedOddSequences`. -/
instance instDecidableNoSupportedOddSequences {m k : ℕ} (E : Fin m → Fin k → Bool) :
    Decidable (NoSupportedOddSequences E) :=
  inferInstanceAs (Decidable (∀ (_ : Fin m) (_ _ : Fin k), _))

/-! ### Local-extremum parity and Rolle set -/

/-- At a local maximum `ξ` of a non-constant real polynomial `g`, `g.derivative` has odd root
multiplicity at `ξ`. -/
private theorem odd_rootMultiplicity_derivative_of_isLocalMax {g : ℝ[X]} {ξ : ℝ}
    (hg' : g.derivative ≠ 0) (hmax : IsLocalMax (fun t => g.eval t) ξ) :
    Odd (g.derivative.rootMultiplicity ξ) := by
  let h : ℝ[X] := g - C (g.eval ξ)
  have hderiv : h.derivative = g.derivative := by simp [h]
  have hh0 : h ≠ 0 := fun h0 => hg' (by rw [← hderiv, h0, derivative_zero])
  have hhroot : h.IsRoot ξ := by simp [h]
  set s := h.rootMultiplicity ξ
  have hs_pos : 0 < s := (rootMultiplicity_pos hh0).2 hhroot
  obtain ⟨q, hhq, hndvd⟩ := h.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hh0 ξ
  have hq0 : q.eval ξ ≠ 0 := mt dvd_iff_isRoot.2 hndvd
  have hs_even : Even s := by_contra fun hnot => by
    have hs_odd : Odd s := Nat.not_even_iff_odd.mp hnot
    have hle_ev : ∀ᶠ t in 𝓝 ξ, h.eval t ≤ 0 :=
      hmax.mono fun t ht => by simpa [h] using sub_nonpos.mpr ht
    have hq_ev : ∀ᶠ t in 𝓝 ξ, 0 < q.eval t * q.eval ξ :=
      (q.continuous.continuousAt.mul continuousAt_const).eventually
        (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hq0))
    obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff.mp (hle_ev.and hq_ev)
    obtain ⟨sgn, hsgn_abs, hsgn_pow, hsgn_q⟩ :
        ∃ sgn : ℝ, |sgn| = 1 ∧ sgn ^ s = sgn ∧ 0 < sgn * q.eval ξ :=
      (lt_or_gt_of_ne hq0).elim
        (fun hneg => ⟨-1, by norm_num, hs_odd.neg_one_pow, by linarith⟩)
        (fun hpos => ⟨1, by norm_num, one_pow s, by linarith⟩)
    obtain ⟨hht, hqt⟩ := hboth (y := ξ + sgn * (δ / 2)) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn_abs, one_mul, abs_of_pos (half_pos hδ)]
      linarith)
    have hqt_sgn : 0 < sgn * q.eval (ξ + sgn * (δ / 2)) := by nlinarith [mul_self_pos.mpr hq0]
    have heval : h.eval (ξ + sgn * (δ / 2)) =
        (δ / 2) ^ s * (sgn * q.eval (ξ + sgn * (δ / 2))) := by
      rw [hhq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left, mul_pow, hsgn_pow]
      ring
    nlinarith [pow_pos (half_pos hδ) s]
  rw [← hderiv, derivative_rootMultiplicity_of_root hhroot]
  obtain ⟨k, hk⟩ := hs_even
  exact ⟨k - 1, by omega⟩

/-- Rolle's theorem with odd multiplicity for real polynomials: between any two distinct roots
`a < b` of a nonzero polynomial `g : ℝ[X]`, there exists `ξ ∈ (a, b)` where `g` does not vanish
and `g.derivative` has an odd-multiplicity root. -/
private theorem exists_odd_rootMultiplicity_derivative_between {g : ℝ[X]} (hg : g ≠ 0)
    {a b : ℝ} (hab : a < b) (ha : g.eval a = 0) (hb : g.eval b = 0) :
    ∃ ξ ∈ Set.Ioo a b, g.eval ξ ≠ 0 ∧ Odd (g.derivative.rootMultiplicity ξ) := by
  obtain ⟨c, hcIoo, hcnot⟩ :=
    ((Set.Ioo_infinite hab).sdiff g.roots.toFinset.finite_toSet).nonempty
  have hcne : g.eval c ≠ 0 := fun hc0 =>
    hcnot (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hg).mpr hc0)))
  clear hcnot
  wlog hpos : 0 < g.eval c generalizing g
  · obtain ⟨ξ, hξ, hne', hodd'⟩ := this (neg_ne_zero.mpr hg) (by simp [ha]) (by simp [hb])
      (by simp [hcne])
      ((eval_neg (p := g) (x := c)).symm ▸ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcne))
    refine ⟨ξ, hξ, by simpa using hne', ?_⟩
    rwa [derivative_neg, neg_eq_neg_one_mul, ← C_1, ← C_neg,
      rootMultiplicity_C_mul (by norm_num : (-1 : ℝ) ≠ 0)] at hodd'
  obtain ⟨ξ, hξIcc, hξmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) g.continuous.continuousOn
  have hξpos : 0 < g.eval ξ := hpos.trans_le (hξmax ⟨hcIoo.1.le, hcIoo.2.le⟩)
  have hξa : a < ξ := lt_of_le_of_ne hξIcc.1 fun h => hξpos.ne' (h ▸ ha)
  have hξb : ξ < b := lt_of_le_of_ne hξIcc.2 fun h => hξpos.ne' (h ▸ hb)
  have hg' : g.derivative ≠ 0 := fun h0 => hξpos.ne' <|
    (by rw [eq_C_of_derivative_eq_zero h0, eval_C, eval_C] : g.eval ξ = g.eval a).trans ha
  exact ⟨ξ, ⟨hξa, hξb⟩, hξpos.ne', odd_rootMultiplicity_derivative_of_isLocalMax hg'
    (hξmax.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hξa, hξb⟩) Set.Ioo_subset_Icc_self))⟩

/-- Rolle set for a nonzero real polynomial: given a finite set `A` of roots of `g`, there exists
a finite set `R` of cardinality `A.card - 1`, disjoint from `A`, whose elements all satisfy
`g.eval ξ ≠ 0`, `Odd (g.derivative.rootMultiplicity ξ)`, and lie strictly between two elements of
`A`. -/
private theorem exists_rolle_finset {g : ℝ[X]} (hg : g ≠ 0) {A : Finset ℝ}
    (hroot : ∀ t ∈ A, g.eval t = 0) :
    ∃ R : Finset ℝ, R.card = A.card - 1 ∧ Disjoint A R ∧
      ∀ ξ ∈ R, g.eval ξ ≠ 0 ∧ Odd (g.derivative.rootMultiplicity ξ) ∧
        ∃ a ∈ A, ∃ b ∈ A, a < ξ ∧ ξ < b := by
  classical
  let a : Fin A.card ↪o ℝ := A.orderEmbOfFin rfl
  choose ξ hξIoo hξne hξodd using fun q : Fin (A.card - 1) =>
    exists_odd_rootMultiplicity_derivative_between hg (a.strictMono (by simp [Fin.lt_def]))
      (hroot _ (A.orderEmbOfFin_mem rfl ⟨q.val, by omega⟩))
      (hroot _ (A.orderEmbOfFin_mem rfl ⟨q.val + 1, by omega⟩))
  have hξ_mono : StrictMono ξ := fun q1 q2 hq =>
    (hξIoo q1).2.trans_le ((a.monotone (Fin.mk_le_mk.mpr (by omega))).trans (hξIoo q2).1.le)
  refine ⟨Finset.univ.image ξ, by
      rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ, Fintype.card_fin],
    Finset.disjoint_left.mpr fun t htA htR => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp htR
      exact hξne q (hroot _ htA),
    fun t htR => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp htR
      exact ⟨hξne q, hξodd q, a ⟨q.val, by omega⟩, A.orderEmbOfFin_mem rfl _,
        a ⟨q.val + 1, by omega⟩, A.orderEmbOfFin_mem rfl _, (hξIoo q).1, (hξIoo q).2⟩⟩

/-! ### Consecutive horizontal block lengths -/

/-- Length of the contiguous block of `true` entries in row `i` starting at column `r`. -/
private def blockLen {m k : ℕ} (E : Fin m → Fin k → Bool) (i : Fin m) (r : ℕ) : ℕ :=
  if h : r < k then
    if E i ⟨r, h⟩ = true then 1 + blockLen E i (r + 1) else 0
  else 0
termination_by k - r

private theorem blockLen_eq_zero_of_false {m k : ℕ} {E : Fin m → Fin k → Bool} {i : Fin m}
    {r : ℕ} (hr : r < k) (hf : E i ⟨r, hr⟩ = false) :
    blockLen E i r = 0 := by
  rw [blockLen]
  simp [hr, hf]

private theorem blockLen_eq_succ_of_true {m k : ℕ} {E : Fin m → Fin k → Bool} {i : Fin m}
    {r : ℕ} (hr : r < k) (ht : E i ⟨r, hr⟩ = true) :
    blockLen E i r = 1 + blockLen E i (r + 1) := by
  conv_lhs => rw [blockLen]
  simp [hr, ht]

private theorem blockLen_le_sub {m k : ℕ} (E : Fin m → Fin k → Bool) (i : Fin m) (r : ℕ) :
    blockLen E i r ≤ k - r := by
  rw [blockLen]
  split_ifs with hr ht
  · have := blockLen_le_sub E i (r + 1)
    omega
  all_goals omega
termination_by k - r

private theorem entry_eq_true_of_lt_blockLen {m k : ℕ} {E : Fin m → Fin k → Bool} {i : Fin m}
    {r s : ℕ} (hs : s < blockLen E i r) : ∃ hrs : r + s < k, E i ⟨r + s, hrs⟩ = true := by
  rw [blockLen] at hs
  split_ifs at hs with hr hE
  · cases s with
    | zero => exact ⟨hr, hE⟩
    | succ s' =>
      obtain ⟨hrs', hE'⟩ := entry_eq_true_of_lt_blockLen (E := E) (i := i) (r := r + 1) (s := s')
        (by omega)
      exact ⟨by omega, (congrArg (E i) (Fin.ext (by omega : r + (s' + 1) = r + 1 + s'))).trans hE'⟩
  all_goals omega

private theorem blockLen_end_false {m k : ℕ} {E : Fin m → Fin k → Bool} {i : Fin m}
    {r : ℕ} (h : r + blockLen E i r < k) : E i ⟨r + blockLen E i r, h⟩ = false := by
  have hr : r < k := by omega
  by_cases hE : E i ⟨r, hr⟩ = true
  · have := blockLen_eq_succ_of_true hr hE
    exact (congrArg (E i) (Fin.ext (by omega :
      r + blockLen E i r = r + 1 + blockLen E i (r + 1)))).trans
        (blockLen_end_false (E := E) (i := i) (r := r + 1) (by omega))
  · have hfalse := Bool.eq_false_iff.mpr hE
    have := blockLen_eq_zero_of_false hr hfalse
    exact (congrArg (E i) (Fin.ext (by omega : r + blockLen E i r = r))).trans hfalse
termination_by k - r

private theorem blockLen_le_rootMultiplicity {m k : ℕ} {x : Fin m → ℝ}
    {E : Fin m → Fin k → Bool} {f : ℝ[X]}
    (hzero : ∀ (i : Fin m) (j : Fin k), E i j = true →
      (Polynomial.derivative^[j.val] f).eval (x i) = 0)
    {i : Fin m} {r : ℕ} (hgr : Polynomial.derivative^[r] f ≠ 0) :
    blockLen E i r ≤ (Polynomial.derivative^[r] f).rootMultiplicity (x i) := by
  cases hL : blockLen E i r with
  | zero => exact Nat.zero_le _
  | succ L' =>
    have hlt := lt_rootMultiplicity_of_isRoot_iterate_derivative hgr (t := x i) (n := L')
      fun s hs => by
        obtain ⟨hrs, hEt⟩ := entry_eq_true_of_lt_blockLen (E := E) (i := i) (r := r) (s := s)
          (by omega)
        rw [IsRoot, ← Function.iterate_add_apply, add_comm]
        exact hzero i ⟨r + s, hrs⟩ hEt
    omega

/-- **Atkinson–Sharma supported-collision parity step:** when an odd-multiplicity root of
`derivative^[r + 1] f` lands on a supported block start `(i, r + 1)` where `derivative^[r] f` does
not vanish, `NoSupportedOddSequences` forces even block length and therefore at least one unit of
extra root multiplicity. -/
private theorem blockLen_add_one_le_of_supported_odd {m k : ℕ} {x : Fin m → ℝ}
    {E : Fin m → Fin k → Bool} (hno_odd : NoSupportedOddSequences E) {f : ℝ[X]}
    (hzero : ∀ (i : Fin m) (j : Fin k), E i j = true →
      (Polynomial.derivative^[j.val] f).eval (x i) = 0)
    {i : Fin m} {r : ℕ} (hr1 : r + 1 < k) (hE : E i ⟨r + 1, hr1⟩ = true)
    (hgr1 : Polynomial.derivative^[r + 1] f ≠ 0)
    (hne : (Polynomial.derivative^[r] f).eval (x i) ≠ 0)
    (hodd : Odd ((Polynomial.derivative^[r + 1] f).rootMultiplicity (x i)))
    (hsupp : IsSupported E i ⟨r + 1, hr1⟩) :
    blockLen E i (r + 1) + 1 ≤ (Polynomial.derivative^[r + 1] f).rootMultiplicity (x i) := by
  have hle := blockLen_le_sub E i (r + 1)
  have hpos : 1 ≤ blockLen E i (r + 1) := blockLen_eq_succ_of_true hr1 hE ▸ Nat.le_add_right 1 _
  have hmax : IsMaximalSequence E i ⟨r + 1, hr1⟩ ⟨r + 1 + blockLen E i (r + 1) - 1, by omega⟩ :=
    ⟨Fin.mk_le_mk.mpr (by omega), fun j hj1 hj2 => by
      change r + 1 ≤ j.val at hj1
      change j.val ≤ r + 1 + blockLen E i (r + 1) - 1 at hj2
      obtain ⟨_, hEt⟩ := entry_eq_true_of_lt_blockLen (E := E) (i := i) (r := r + 1)
        (s := j.val - (r + 1)) (by omega)
      exact (congrArg (E i) (Fin.ext (by omega : j.val = r + 1 + (j.val - (r + 1))))).trans hEt,
    fun _ => Bool.eq_false_iff.mpr fun hEt => hne (hzero i ⟨r, by omega⟩ hEt),
    fun hlt => by
      change r + 1 + blockLen E i (r + 1) - 1 + 1 < k at hlt
      exact (congrArg (E i) (Fin.ext (by omega :
        r + 1 + blockLen E i (r + 1) - 1 + 1 = r + 1 + blockLen E i (r + 1)))).trans
          (blockLen_end_false (E := E) (i := i) (r := r + 1) (by omega))⟩
  have heven : Even (blockLen E i (r + 1)) := by
    simpa only [show r + 1 + blockLen E i (r + 1) - 1 - (r + 1) + 1 =
      blockLen E i (r + 1) by omega] using hno_odd i _ _ hmax hsupp
  have hmul := blockLen_le_rootMultiplicity hzero (i := i) (r := r + 1) hgr1
  have hne_mul : (Polynomial.derivative^[r + 1] f).rootMultiplicity (x i) ≠ blockLen E i (r + 1) :=
    fun heq => (Nat.not_even_iff_odd.mpr hodd) (heq ▸ heven)
  omega

/-! ### Rolle induction for Atkinson–Sharma -/

/-- Column-prefix count `M(r) = #{(i, j) | j ≤ r ∧ E i j = true}`. -/
private def prefixCount {m k : ℕ} (E : Fin m → Fin k → Bool) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin k)).filter
    fun p => p.2.val ≤ r ∧ E p.1 p.2 = true).card

private theorem prefixCount_eq_sum {m k : ℕ} (E : Fin m → Fin k → Bool) (r : ℕ) :
    prefixCount E r =
      ∑ j : Fin k, if j.val ≤ r then
        (Finset.univ.filter fun i : Fin m => E i j = true).card else 0 := by
  rw [prefixCount, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · simp only [hj, true_and, Finset.card_filter]
  · simp [hj]

private theorem prefixCount_succ {m k : ℕ} (E : Fin m → Fin k → Bool) {r : ℕ} (hr : r + 1 < k) :
    prefixCount E (r + 1) =
      prefixCount E r + (Finset.univ.filter fun i : Fin m => E i ⟨r + 1, hr⟩ = true).card := by
  rw [prefixCount_eq_sum, prefixCount_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r + 1, hr⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r + 1, hr⟩)]
  simp only [le_refl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ r + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp only [show j.val ≤ r + 1 ↔ j.val ≤ r by omega]

/-- Inductive invariant at derivative order `r`: a finite set `A` of real roots of
`derivative^[r] f` together with active node indices `B ⊆ Fin m` carrying an extra unit of root
multiplicity beyond their remaining horizontal block length. -/
private structure RolleWitness {m k : ℕ} (x : Fin m → ℝ) (E : Fin m → Fin k → Bool)
    (f : ℝ[X]) (r : ℕ) where
  A : Finset ℝ
  B : Finset (Fin m)
  B_sub_A : ∀ i ∈ B, x i ∈ A
  B_active : ∀ i ∈ B, ∃ hr : r < k, E i ⟨r, hr⟩ = true
  count : prefixCount E r ≤ A.card + B.card + r
  roots : ∀ t ∈ A, (Polynomial.derivative^[r] f).eval t = 0
  double : ∀ i ∈ B, blockLen E i r + 1 ≤ (Polynomial.derivative^[r] f).rootMultiplicity (x i)
  hull : ∀ t ∈ A,
    (∃ i₁ : Fin m, ∃ j₁ : Fin k, j₁.val ≤ r ∧ E i₁ j₁ = true ∧ x i₁ ≤ t) ∧
    (∃ i₂ : Fin m, ∃ j₂ : Fin k, j₂.val ≤ r ∧ E i₂ j₂ = true ∧ t ≤ x i₂)

private theorem RolleWitness.A_nonempty {m k : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    {E : Fin m → Fin k → Bool} (hpolya : PolyaCondition E) {f : ℝ[X]} {r : ℕ} (hr : r < k)
    (W : RolleWitness x E f r) : W.A.Nonempty := by
  have hpr : r + 1 ≤ prefixCount E r := hpolya r hr
  have hsub : W.B.image x ⊆ W.A := Finset.image_subset_iff.mpr W.B_sub_A
  finset_card [hx.injective, hsub, W.count, hpr]

private theorem rolleWitness_zero {m k : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    {E : Fin m → Fin k → Bool} (hk : 0 < k) {f : ℝ[X]}
    (hzero : ∀ (i : Fin m) (j : Fin k), E i j = true →
      (Polynomial.derivative^[j.val] f).eval (x i) = 0) :
    Nonempty (RolleWitness x E f 0) := by
  refine ⟨⟨(Finset.univ.filter fun i : Fin m => E i ⟨0, hk⟩ = true).image x, ∅, by simp, by simp,
    ?_, fun _ ht => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact hzero i ⟨0, hk⟩ (Finset.mem_filter.mp hi).2,
    by simp, fun _ ht => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hE := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i, ⟨0, hk⟩, le_rfl, hE, le_rfl⟩, ⟨i, ⟨0, hk⟩, le_rfl, hE, le_rfl⟩⟩⟩⟩
  rw [Finset.card_empty, add_zero, add_zero, Finset.card_image_of_injective _ hx.injective,
    prefixCount_eq_sum, Finset.sum_eq_single ⟨0, hk⟩
      (fun j _ hj => by
        simp [show ¬ j.val ≤ 0 from Nat.not_le.mpr (Nat.pos_of_ne_zero fun h => hj (Fin.ext h))])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp

private theorem RolleWitness.double_succ {m k : ℕ} {x : Fin m → ℝ}
    {E : Fin m → Fin k → Bool} {f : ℝ[X]} {r : ℕ} (W : RolleWitness x E f r)
    {i : Fin m} (hiB : i ∈ W.B) :
    blockLen E i (r + 1) + 1 ≤ (Polynomial.derivative^[r + 1] f).rootMultiplicity (x i) := by
  have ⟨hr, hEr⟩ := W.B_active i hiB
  have := blockLen_eq_succ_of_true hr hEr
  have := W.double i hiB
  have hmul := rootMultiplicity_sub_one_le_derivative_rootMultiplicity (Polynomial.derivative^[r] f)
    (x i)
  rw [← Function.iterate_succ_apply' (f := Polynomial.derivative), Nat.succ_eq_add_one] at hmul
  omega

private theorem RolleWitness.hull_between {m k : ℕ} {x : Fin m → ℝ}
    {E : Fin m → Fin k → Bool} {f : ℝ[X]} {r : ℕ} (W : RolleWitness x E f r)
    {t a b : ℝ} (haA : a ∈ W.A) (hbA : b ∈ W.A) (ha_lt : a < t) (hb_lt : t < b) :
    (∃ i₁ : Fin m, ∃ j₁ : Fin k, j₁.val ≤ r ∧ E i₁ j₁ = true ∧ x i₁ < t) ∧
    (∃ i₂ : Fin m, ∃ j₂ : Fin k, j₂.val ≤ r ∧ E i₂ j₂ = true ∧ t < x i₂) := by
  obtain ⟨⟨i₁, j₁, hj₁, hE₁, hx₁⟩, _⟩ := W.hull a haA
  obtain ⟨_, ⟨i₂, j₂, hj₂, hE₂, hx₂⟩⟩ := W.hull b hbA
  exact ⟨⟨i₁, j₁, hj₁, hE₁, hx₁.trans_lt ha_lt⟩, ⟨i₂, j₂, hj₂, hE₂, hb_lt.trans_le hx₂⟩⟩

private theorem rolleWitness_step {m k : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    {E : Fin m → Fin k → Bool} (hpolya : PolyaCondition E) (hno_odd : NoSupportedOddSequences E)
    {f : ℝ[X]}
    (hzero : ∀ (i : Fin m) (j : Fin k), E i j = true →
      (Polynomial.derivative^[j.val] f).eval (x i) = 0)
    {r : ℕ} (hr1 : r + 1 < k) (hgr : Polynomial.derivative^[r] f ≠ 0)
    (hgr1 : Polynomial.derivative^[r + 1] f ≠ 0) (W : RolleWitness x E f r) :
    Nonempty (RolleWitness x E f (r + 1)) := by
  classical
  have hA_pos : 1 ≤ W.A.card := Finset.card_pos.mpr (W.A_nonempty hx hpolya (by omega))
  obtain ⟨R, hR_card, hAR_disj, hR_prop⟩ := exists_rolle_finset hgr W.roots
  let E1_idx : Finset (Fin m) := Finset.univ.filter fun i : Fin m => E i ⟨r + 1, hr1⟩ = true
  let E1 : Finset ℝ := E1_idx.image x
  let Bx : Finset ℝ := W.B.image x
  let B' : Finset (Fin m) := E1_idx.filter fun i => x i ∈ Bx ∪ R
  have hBx_sub : Bx ⊆ W.A := Finset.image_subset_iff.mpr W.B_sub_A
  have hB'_img : B'.image x = (Bx ∪ R) ∩ E1 := Finset.ext fun t => by
    simp only [B', E1, mem_image, mem_inter, mem_filter]
    exact ⟨fun ⟨i, ⟨hE, hBR⟩, h⟩ => ⟨h ▸ hBR, i, hE, h⟩,
      fun ⟨hBR, i, hE, h⟩ => ⟨i, ⟨hE, h ▸ hBR⟩, h⟩⟩
  refine ⟨⟨(Bx ∪ R) ∪ E1, B',
    fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_filter.mp hi).1),
    fun i hi => ⟨hr1, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [prefixCount_succ E hr1]
    change prefixCount E r + E1_idx.card ≤ _
    finset_card [hx.injective, hBx_sub, hAR_disj, hB'_img, hR_card, W.count, hA_pos]
  · intro t ht
    rcases Finset.mem_union.mp ht with htBR | htE1
    · rcases Finset.mem_union.mp htBR with htB | htR
      · obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp htB
        exact (rootMultiplicity_pos hgr1).mp (lt_of_lt_of_le (Nat.succ_pos _) (W.double_succ hiB))
      · exact (rootMultiplicity_pos hgr1).mp
          (Function.iterate_succ_apply' Polynomial.derivative r f ▸ (hR_prop t htR).2.1).pos
    · obtain ⟨i, hiE, rfl⟩ := Finset.mem_image.mp htE1
      exact hzero i ⟨r + 1, hr1⟩ (Finset.mem_filter.mp hiE).2
  · intro i hiB'
    obtain ⟨hiE, hiBR⟩ := Finset.mem_filter.mp hiB'
    rcases Finset.mem_union.mp hiBR with hiB | hiR
    · obtain ⟨i', hi'B, heq⟩ := Finset.mem_image.mp hiB
      exact hx.injective heq ▸ W.double_succ hi'B
    · obtain ⟨hne, hodd, a, haA, b, hbA, ha_lt, hb_lt⟩ := hR_prop (x i) hiR
      obtain ⟨⟨i₁, j₁, hj₁, hE₁, hx₁⟩, ⟨i₂, j₂, hj₂, hE₂, hx₂⟩⟩ :=
        W.hull_between haA hbA ha_lt hb_lt
      exact blockLen_add_one_le_of_supported_odd hno_odd hzero hr1 (Finset.mem_filter.mp hiE).2
        hgr1 hne (Function.iterate_succ_apply' Polynomial.derivative r f ▸ hodd)
        ⟨⟨i₁, j₁, hx.lt_iff_lt.mp hx₁, Nat.lt_succ_of_le hj₁, hE₁⟩,
          ⟨i₂, j₂, hx.lt_iff_lt.mp hx₂, Nat.lt_succ_of_le hj₂, hE₂⟩⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with htBR | htE1
    · rcases Finset.mem_union.mp htBR with htB | htR
      · obtain ⟨⟨i₁, j₁, hj₁, hE₁, hx₁⟩, ⟨i₂, j₂, hj₂, hE₂, hx₂⟩⟩ := W.hull t (hBx_sub htB)
        exact ⟨⟨i₁, j₁, Nat.le_succ_of_le hj₁, hE₁, hx₁⟩, ⟨i₂, j₂, Nat.le_succ_of_le hj₂, hE₂, hx₂⟩⟩
      · obtain ⟨_, _, a, haA, b, hbA, ha_lt, hb_lt⟩ := hR_prop t htR
        obtain ⟨⟨i₁, j₁, hj₁, hE₁, hx₁⟩, ⟨i₂, j₂, hj₂, hE₂, hx₂⟩⟩ :=
          W.hull_between haA hbA ha_lt hb_lt
        exact ⟨⟨i₁, j₁, Nat.le_succ_of_le hj₁, hE₁, hx₁.le⟩,
          ⟨i₂, j₂, Nat.le_succ_of_le hj₂, hE₂, hx₂.le⟩⟩
    · obtain ⟨i, hiE, rfl⟩ := Finset.mem_image.mp htE1
      exact ⟨⟨i, ⟨r + 1, hr1⟩, le_rfl, (Finset.mem_filter.mp hiE).2, le_rfl⟩,
        ⟨i, ⟨r + 1, hr1⟩, le_rfl, (Finset.mem_filter.mp hiE).2, le_rfl⟩⟩

/-- Homogeneous uniqueness for real Birkhoff interpolation (step toward #10772): if an `m × k`
binary incidence matrix `E` satisfies the Pólya condition and has no supported odd sequences, then
any real polynomial `f` of degree less than `k` whose `j`-th derivative vanishes at `x i` whenever
`E i j = true` (for strictly increasing nodes `x`) is identically zero. -/
theorem eq_zero_of_polya_no_supported_odd {m k : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    {E : Fin m → Fin k → Bool} (hpolya : PolyaCondition E)
    (hno_odd : NoSupportedOddSequences E) {f : ℝ[X]} (hf : f.degree < k)
    (hzero : ∀ (i : Fin m) (j : Fin k), E i j = true →
      (Polynomial.derivative^[j.val] f).eval (x i) = 0) :
    f = 0 := by
  by_contra hf0
  set d := f.natDegree
  have hdk : d < k := (natDegree_lt_iff_degree_lt hf0).mpr hf
  have hderiv_ne : ∀ r ≤ d, Polynomial.derivative^[r] f ≠ 0 := fun r hr h0 => by
    have hcoeff := congrArg (fun p => p.coeff (d - r)) h0
    rw [coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel hr, nsmul_eq_mul] at hcoeff
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne')
      (leadingCoeff_ne_zero.mpr hf0) hcoeff
  have hwitness : ∀ r ≤ d, Nonempty (RolleWitness x E f r) := fun r => by
    induction r with
    | zero => exact fun _ => rolleWitness_zero hx (by omega) hzero
    | succ r ih =>
      intro hr
      obtain ⟨W⟩ := ih (by omega)
      exact rolleWitness_step hx hpolya hno_odd hzero (by omega)
        (hderiv_ne r (by omega)) (hderiv_ne (r + 1) hr) W
  obtain ⟨W⟩ := hwitness d le_rfl
  obtain ⟨t, htA⟩ := W.A_nonempty hx hpolya hdk
  have hconst := eq_C_of_natDegree_eq_zero (p := Polynomial.derivative^[d] f)
    (Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative f d).trans (Nat.sub_self d).le))
  exact hderiv_ne d le_rfl <| by
    rw [hconst, ← eval_C (a := (Polynomial.derivative^[d] f).coeff 0) (x := t), ← hconst,
      W.roots t htA, C_0]

/-! ### Boundary and non-vacuity witnesses -/

/-- Supported *even*-sequence witness (length 2 in row 1, columns 1–2): both `PolyaCondition` and
`NoSupportedOddSequences` hold while `IsSupported` holds on row 1. -/
private example :
    let E : Fin 3 → Fin 4 → Bool :=
      ![![true, false, false, false], ![false, true, true, false], ![true, false, false, false]]
    PolyaCondition E ∧ IsSupported E 1 1 ∧ NoSupportedOddSequences E := by
  decide

/-- Necessity of `NoSupportedOddSequences`: for `x = ![1, 2, 3]` and the supported odd sequence at
`(1, 1)`, `PolyaCondition` holds yet `(X - 2)^2 - 1 ≠ 0` vanishes on all entries of `E`. -/
private example :
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let E : Fin 3 → Fin 3 → Bool :=
      ![![true, false, false], ![false, true, false], ![true, false, false]]
    let f : ℝ[X] := (X - C 2) ^ 2 - 1
    StrictMono x ∧ PolyaCondition E ∧ ¬ NoSupportedOddSequences E ∧
      f ≠ 0 ∧ f.degree < (3 : ℕ) ∧
      ∀ (i : Fin 3) (j : Fin 3), E i j = true →
        (Polynomial.derivative^[j.val] f).eval (x i) = 0 := by
  intro x E f
  have hmono : StrictMono x := fun a b hab => by
    fin_cases a <;> fin_cases b
    all_goals simp only [Fin.lt_def, x] at hab ⊢
    all_goals first | omega | norm_num
  have hf0 : f ≠ 0 := fun h0 => by
    have := congrArg (eval 2) h0
    simp [f] at this
  have hfdeg : f.degree < (3 : ℕ) := (natDegree_lt_iff_degree_lt hf0).mp <| by
    have hlin : (X - C (2 : ℝ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    have hsq : ((X - C (2 : ℝ)) ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    have hnat : f.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le hsq (by simp))
    omega
  refine ⟨hmono, by decide, by decide, hf0, hfdeg, fun i j hE => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [E] at hE
  · simp [f, x]
    norm_num
  · simp [f, x, derivative_pow]
  · simp [f, x]
    norm_num

end Cslib.ForMathlib.Polynomial.Birkhoff
