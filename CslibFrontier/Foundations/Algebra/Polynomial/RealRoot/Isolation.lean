/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RatPoly
public import Mathlib.FieldTheory.Perfect
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.LinarithCast

/-!
# Certified Real-Root Isolation via Sturm Bisection

This module implements executable Sturm-count bisection over `ℚ[X]` (`isolateRoots`), returning
sorted rational isolating intervals `RootInterval`. It proves soundness, completeness, Cauchy
enclosure, root ordering, and an exact strictly monotone bijection with the real roots of any
separable (equivalently squarefree) rational polynomial.

## Main definitions

* `Cslib.RealRoot.RootInterval`: rational interval `[lower, upper]` together with
  `RootInterval.IsIsolatingFor` and `RootInterval.IsHalfOpenIsolatingFor`.
* `Cslib.RealRoot.refineLeftLoop`, `Cslib.RealRoot.refineLeftRoot`,
  `Cslib.RealRoot.isolateIoc`, `Cslib.RealRoot.isolateRoots`: computable Sturm-bisection
  real-root isolator on `List ℚ`.
* `Cslib.RealRoot.isolatedRoot`: subtype map sending each interval index to the unique real root
  inside that interval.
* `Cslib.RealRoot.isolatePolyRoots`, `Cslib.RealRoot.polyIsolatedRoot`: `Polynomial ℚ` wrappers via
  `Polynomial.coeffsBelow`.

## Main results

* `Cslib.RealRoot.isolateRoots_isIsolatingFor`, `Cslib.RealRoot.isolateRoots_pairwise`,
  `Cslib.RealRoot.isolateRoots_complete`, `Cslib.RealRoot.isolateRoots_length_eq_card_roots`,
  `Cslib.RealRoot.isolatedRoot_strictMono`, `Cslib.RealRoot.isolateRoots_bijective`:
  correctness, ordering, completeness, and strictly monotone bijection onto real roots of any
  separable (squarefree) polynomial.
* `Cslib.RealRoot.not_two_roots_of_width_le`: at the Mignotte bisection depth, an interval of
  the dyadic width contains at most one real root.
* `Cslib.RealRoot.polyIsolatedRoot_mem`, `Cslib.RealRoot.polyIsolatedRoot_strictMono`,
  `Cslib.RealRoot.isolatePolyRoots_bijective`: squarefree `Polynomial ℚ` versions.

## References

The `List ℚ` Sturm-bisection isolator `isolateRoots` (which can return touching intervals
`I₁.upper ≤ I₂.lower`) and left-endpoint root refinement are this library's own construction,
built on the Sturm counting and root-separation ingredients below; [BasuPollackRoy2006], §10.2,
Algorithm 10.4 (pp. 373–374, over integer coefficients using Bernstein coefficient variation and
returning open rational intervals and singleton rational roots) is related work.

* [BasuPollackRoy2006], Theorem 2.50, p. 52 (Sturm counting ingredient; adapted to `(a, b]` over
  `ℝ`)
* [Mahler1964], pp. 257–262 (discriminant/Mahler-measure separation ingredient; equation locator
  unverified)
* [Mignotte1982], Theorem 3 (pp. 260–261) and Theorem 5 with integral corollary (p. 262; Landau
  norm comparison and root-separation ingredients)
-/

public section

namespace Cslib.RealRoot

open Polynomial

/-- Closed rational interval `[lower, upper]` representing an isolated real root. -/
structure RootInterval where
  /-- Left rational endpoint of the isolating interval. -/
  lower : ℚ
  /-- Right rational endpoint of the isolating interval. -/
  upper : ℚ
  deriving @[expose] DecidableEq, Repr

/-- Closed-interval root isolation predicate: `I.lower ≤ I.upper` and `[I.lower, I.upper]`
contains a unique real root of `p`. -/
@[expose] def RootInterval.IsIsolatingFor (I : RootInterval) (p : ℝ[X]) : Prop :=
  I.lower ≤ I.upper ∧
    ∃! r : ℝ, (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ p.IsRoot r

/-- Half-open-interval root isolation predicate: `I.lower < I.upper` and `(I.lower, I.upper]`
contains a unique real root of `p`. -/
def RootInterval.IsHalfOpenIsolatingFor (I : RootInterval) (p : ℝ[X]) : Prop :=
  I.lower < I.upper ∧
    ∃! r : ℝ, (I.lower : ℝ) < r ∧ r ≤ (I.upper : ℝ) ∧ p.IsRoot r

/-- Inner loop shrinking `(u, v]` away from a root at `u` when `(u, v]` contains a unique root
of `t`. -/
@[expose] def refineLeftLoop (t : List ℚ) (seq : List (List ℚ)) :
    ℕ → ℚ → ℚ → ℕ → RootInterval
  | 0, u, v, _ => { lower := u, upper := v }
  | fuel + 1, u, v, vu =>
    let m := (u + v) / 2
    let vm := sturmVariationsList seq m
    if vm = vu then
      { lower := m, upper := v }
    else if evalCoeffList m t = 0 then
      { lower := m, upper := m }
    else
      refineLeftLoop t seq fuel u m vu

/-- Convert a half-open isolating interval `(u, v]` (`u < v`, `V(u) - V(v) = 1`) into a closed
isolating interval `[a, b] ⊆ [u, v]`, strictly separating `u` when `t` vanishes at `u`. -/
@[expose] def refineLeftRoot (t : List ℚ) (seq : List (List ℚ)) (fuel : ℕ)
    (u v : ℚ) (vu : ℕ) : RootInterval :=
  if evalCoeffList v t = 0 then
    { lower := v, upper := v }
  else if evalCoeffList u t ≠ 0 then
    { lower := u, upper := v }
  else
    refineLeftLoop t seq fuel u v vu

/-- Recursive Sturm-count bisection on `(u, v]` with cached endpoint variation counts `vu` and
`vv`. -/
@[expose] def isolateIoc (t : List ℚ) (seq : List (List ℚ)) (depthBound : ℕ) :
    ℕ → ℚ → ℚ → ℕ → ℕ → List RootInterval
  | fuel, u, v, vu, vv =>
    let count := vu - vv
    if count = 0 then
      []
    else if count = 1 then
      [refineLeftRoot t seq depthBound u v vu]
    else
      match fuel with
      | 0 => []
      | fuel' + 1 =>
        let m := (u + v) / 2
        let vm := sturmVariationsList seq m
        isolateIoc t seq depthBound fuel' u m vu vm ++
          isolateIoc t seq depthBound fuel' m v vm vv

/-- Executable Sturm-count real-root isolator returning sorted isolating rational intervals for
`ofCoeffList cs`. -/
@[expose] def isolateRoots (cs : List ℚ) : List RootInterval :=
  let t := CoeffList.trim cs
  if t.isEmpty then
    []
  else
    let seq := sturmSeqList cs
    let b : ℚ := (cauchyBoundNat cs : ℚ)
    let depth := mignotteBisectionDepth cs
    let vLeft := sturmVariationsList seq (-b)
    let vRight := sturmVariationsList seq b
    isolateIoc t seq depth depth (-b) b vLeft vRight

theorem sturmVariationsList_antitone {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u ≤ v) :
    sturmVariationsList (sturmSeqList cs) v ≤ sturmVariationsList (sturmSeqList cs) u := by
  simpa only [sturmVariationsList_eq_sturmVariations] using
    Polynomial.sturmVariations_antitone hsep.map (Rat.cast_le.mpr huv)

theorem eval_rat_eq_zero_iff (cs : List ℚ) (x : ℚ) :
    evalCoeffList x (CoeffList.trim cs) = 0 ↔
      ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval (x : ℝ) = 0 := by
  rw [← CoeffList.ofCoeffList_trim cs, ← eq_ratCast (algebraMap ℚ ℝ), Polynomial.eval_map,
    Polynomial.eval₂_hom, eval_ofCoeffList, eq_ratCast, Rat.cast_eq_zero]

theorem card_roots_Ioc_eq {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u ≤ v) :
    sturmVariationsList (sturmSeqList cs) u - sturmVariationsList (sturmSeqList cs) v =
      (((ofCoeffList cs).map (algebraMap ℚ ℝ)).roots.toFinset.filter
        (fun r : ℝ => (u : ℝ) < r ∧ r ≤ (v : ℝ))).card := by
  simpa only [sturmVariationsList_eq_sturmVariations] using
    sturmVariations_sub_eq_card_roots_Ioc hsep.map (Rat.cast_le.mpr huv)

theorem natDegree_ge_two_of_two_roots {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {α β : ℝ} (hα : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot α)
    (hβ : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot β) (hne : α ≠ β) :
    2 ≤ (ofCoeffList cs).natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective (ofCoeffList cs),
    ← Finset.card_pair hne]
  exact Polynomial.card_le_natDegree_of_forall_eval_eq_zero (Polynomial.map_ne_zero hsep.ne_zero)
    fun _ hx => (Finset.mem_insert.mp hx).elim (· ▸ hα) fun h => Finset.mem_singleton.mp h ▸ hβ

/-- At the Mignotte bisection depth, an interval `[a, b]` of the dyadic width
`2 * cauchyBoundNat cs / 2 ^ depth` contains no two distinct real roots of a separable
`ofCoeffList cs`. -/
theorem not_two_roots_of_width_le {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {α β : ℝ} (hα : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot α)
    (hβ : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot β) (hαβ : α < β) {a b : ℚ}
    (haα : (a : ℝ) ≤ α) (hβb : β ≤ (b : ℝ)) {depth : ℕ}
    (hdepth : depth = mignotteBisectionDepth cs)
    (hwidth : (b - a : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ depth) : False := by
  linarith [abs_of_neg (sub_neg.mpr hαβ), hdepth ▸
    dyadic_width_lt_root_sep hsep (natDegree_ge_two_of_two_roots hsep hα hβ hαβ.ne) hα hβ hαβ.ne]

/-- Membership characterization for the roots of `(ofCoeffList cs).map (algebraMap ℚ ℝ)`
filtered to the half-open real interval `(u, v]`. -/
theorem mem_roots_filter_iff {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} {r : ℝ} :
    r ∈ ((ofCoeffList cs).map (algebraMap ℚ ℝ)).roots.toFinset.filter
        (fun x : ℝ => (u : ℝ) < x ∧ x ≤ (v : ℝ)) ↔
      (u : ℝ) < r ∧ r ≤ (v : ℝ) ∧ ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r := by
  simp only [Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots (Polynomial.map_ne_zero hsep.ne_zero)]
  tauto

private theorem unique_root_Ioc_of_card_eq_one {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u ≤ v)
    (hcnt : sturmVariationsList (sturmSeqList cs) u -
      sturmVariationsList (sturmSeqList cs) v = 1) :
    ∃! r : ℝ, (u : ℝ) < r ∧ r ≤ (v : ℝ) ∧
      ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r := by
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (card_roots_Ioc_eq hsep huv ▸ hcnt)
  exact ⟨r₀, (mem_roots_filter_iff hsep).mp (hr₀ ▸ Finset.mem_singleton_self r₀),
    fun _ hr => Finset.mem_singleton.mp (hr₀ ▸ (mem_roots_filter_iff hsep).mpr hr)⟩

theorem no_root_Ioc_of_card_eq_zero {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u ≤ v)
    (hcnt : sturmVariationsList (sturmSeqList cs) u -
      sturmVariationsList (sturmSeqList cs) v = 0)
    {r : ℝ} (hur : (u : ℝ) < r) (hrv : r ≤ (v : ℝ)) :
    ¬((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r := fun hroot =>
  Finset.notMem_empty r ((Finset.card_eq_zero.mp (card_roots_Ioc_eq hsep huv ▸ hcnt)) ▸
    (mem_roots_filter_iff hsep).mpr ⟨hur, hrv, hroot⟩)

private theorem dyadic_half_width_le {cs : List ℚ} {u v : ℚ} {depth : ℕ}
    (hw : (v - u : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ depth) :
    (((u + v) / 2 : ℚ) - u : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ (depth + 1) ∧
      ((v : ℝ) - ((u + v) / 2 : ℚ) : ℝ) ≤
        2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ (depth + 1) := by
  rw [pow_succ, ← div_div]
  exact ⟨by cast_linarith, by cast_linarith⟩

private theorem closed_isolating_of_Ioc_not_left {pR : ℝ[X]} {u v : ℚ} (huv : u ≤ v)
    (hu_not : ¬pR.IsRoot (u : ℝ))
    (huniq : ∃! r : ℝ, (u : ℝ) < r ∧ r ≤ (v : ℝ) ∧ pR.IsRoot r) :
    ({ lower := u, upper := v } : RootInterval).IsIsolatingFor pR :=
  let ⟨r₀, ⟨h1, h2, h3⟩, h⟩ := huniq
  ⟨huv, r₀, ⟨h1.le, h2, h3⟩, fun r ⟨hr1, hr2, hr3⟩ =>
    h r ⟨lt_of_le_of_ne hr1 fun he => hu_not (he ▸ hr3), hr2, hr3⟩⟩

private theorem singleton_isolating_spec {pR : ℝ[X]} {u v x : ℚ} (hux : u < x) (hxv : x ≤ v)
    (hx : pR.IsRoot (x : ℝ)) (huniq : ∃! r : ℝ, (u : ℝ) < r ∧ r ≤ (v : ℝ) ∧ pR.IsRoot r) :
    ({ lower := x, upper := x } : RootInterval).IsIsolatingFor pR ∧
      ∀ r : ℝ, (u : ℝ) < r → r ≤ (v : ℝ) → pR.IsRoot r → (x : ℝ) ≤ r ∧ r ≤ (x : ℝ) :=
  ⟨⟨le_rfl, x, ⟨le_rfl, le_rfl, hx⟩, fun _ ⟨h1, h2, _⟩ => le_antisymm h2 h1⟩,
    fun _ hur hrv hrr => huniq.unique ⟨hur, hrv, hrr⟩
      ⟨Rat.cast_lt.mpr hux, Rat.cast_le.mpr hxv, hx⟩ ▸ ⟨le_rfl, le_rfl⟩⟩

private theorem refineLeftLoop_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ (fuel depth : ℕ) (u v : ℚ),
      depth + fuel = mignotteBisectionDepth cs →
      u < v →
      sturmVariationsList (sturmSeqList cs) u - sturmVariationsList (sturmSeqList cs) v = 1 →
      evalCoeffList u (CoeffList.trim cs) = 0 →
      (v - u : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ depth →
      let I := refineLeftLoop (CoeffList.trim cs) (sturmSeqList cs) fuel u v
        (sturmVariationsList (sturmSeqList cs) u)
      let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
      I.IsIsolatingFor pR ∧ u < I.lower ∧ I.upper ≤ v ∧
        ∀ r : ℝ, (u : ℝ) < r → r ≤ (v : ℝ) → pR.IsRoot r → (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ)
  | 0, depth, u, v, hsum, huv, hcnt, hu_root, hwidth =>
    let ⟨_, ⟨hur, hrv, hr_root⟩, _⟩ := unique_root_Ioc_of_card_eq_one hsep huv.le hcnt
    (not_two_roots_of_width_le hsep ((eval_rat_eq_zero_iff cs u).mp hu_root) hr_root
      hur le_rfl hrv (by omega) hwidth).elim
  | fuel + 1, depth, u, v, hsum, huv, hcnt, hu_root, hwidth => by
    have hum := left_lt_add_div_two.mpr huv
    have hmv := add_div_two_lt_right.mpr huv
    simp only [refineLeftLoop]
    split_ifs with hvm_eq hem
    · have hnoL {r : ℝ} :=
        no_root_Ioc_of_card_eq_zero hsep hum.le (hvm_eq ▸ Nat.sub_self _) (r := r)
      exact ⟨closed_isolating_of_Ioc_not_left hmv.le (hnoL (Rat.cast_lt.mpr hum) le_rfl)
          (unique_root_Ioc_of_card_eq_one hsep hmv.le (hvm_eq ▸ hcnt)), hum, le_rfl,
        fun r hur hrv hrr => ⟨le_of_not_gt fun h => hnoL hur h.le hrr, hrv⟩⟩
    · have ⟨h1, h2⟩ := singleton_isolating_spec hum hmv.le ((eval_rat_eq_zero_iff cs _).mp hem)
        (unique_root_Ioc_of_card_eq_one hsep huv.le hcnt)
      exact ⟨h1, hum, hmv.le, h2⟩
    · have := sturmVariationsList_antitone hsep hum.le
      have := sturmVariationsList_antitone hsep hmv.le
      obtain ⟨ih_iso, ih_low, ih_up, ih_cov⟩ := refineLeftLoop_spec hsep fuel (depth + 1)
        u _ (by omega) hum (by omega) hu_root (dyadic_half_width_le hwidth).1
      exact ⟨ih_iso, ih_low, ih_up.trans hmv.le, fun r hur hrv hrr => ih_cov r hur
        (le_of_not_gt fun h => no_root_Ioc_of_card_eq_zero hsep hmv.le (by omega) h hrv hrr) hrr⟩

private theorem refineLeftRoot_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u < v)
    (hcnt : sturmVariationsList (sturmSeqList cs) u - sturmVariationsList (sturmSeqList cs) v = 1)
    (hwidth : (v - u : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ)) :
    let I := refineLeftRoot (CoeffList.trim cs) (sturmSeqList cs)
      (mignotteBisectionDepth cs) u v (sturmVariationsList (sturmSeqList cs) u)
    let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    I.IsIsolatingFor pR ∧ u ≤ I.lower ∧ I.upper ≤ v ∧
      (evalCoeffList u (CoeffList.trim cs) = 0 → u < I.lower) ∧
      ∀ r : ℝ, (u : ℝ) < r → r ≤ (v : ℝ) → pR.IsRoot r → (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) := by
  have huniq := unique_root_Ioc_of_card_eq_one hsep huv.le hcnt
  dsimp only [refineLeftRoot]
  split_ifs with hev heu
  · have ⟨h1, h2⟩ := singleton_isolating_spec huv le_rfl ((eval_rat_eq_zero_iff cs v).mp hev) huniq
    exact ⟨h1, huv.le, le_rfl, fun _ => huv, h2⟩
  · exact ⟨closed_isolating_of_Ioc_not_left huv.le
        (fun h => heu ((eval_rat_eq_zero_iff cs u).mpr h)) huniq,
      le_rfl, le_rfl, fun h0 => absurd h0 heu, fun _ hur hrv _ => ⟨hur.le, hrv⟩⟩
  · have ⟨hiso, hlow, hup, hcov⟩ := refineLeftLoop_spec hsep (mignotteBisectionDepth cs) 0
      u v (Nat.zero_add _) huv hcnt (not_not.mp heu)
      (by simpa only [pow_zero, div_one] using hwidth)
    exact ⟨hiso, hlow.le, hup, fun _ => hlow, hcov⟩

/-- Separation invariant between consecutive isolating intervals: either `I₁.upper < I₂.lower`, or
`I₁.upper = I₂.lower` and that shared rational boundary point is not a root of `p`. -/
@[expose] def IntervalGapOk (p : ℝ[X]) (I₁ I₂ : RootInterval) : Prop :=
  I₁.upper < I₂.lower ∨ (I₁.upper = I₂.lower ∧ p.eval (I₁.upper : ℝ) ≠ 0)

private theorem intervalGapOk_of_mid {p : ℝ[X]} {m : ℚ} {I₁ I₂ : RootInterval}
    (h1 : I₁.upper ≤ m) (h2 : m ≤ I₂.lower) (hstrict : p.eval (m : ℝ) = 0 → m < I₂.lower) :
    IntervalGapOk p I₁ I₂ :=
  (lt_or_eq_of_le h1).elim (fun h => Or.inl (lt_of_lt_of_le h h2)) fun h1eq =>
    (lt_or_eq_of_le (h1eq ▸ h2)).imp id fun h2eq =>
      ⟨h2eq, fun hm0 => (hstrict (h1eq ▸ hm0)).ne (h1eq ▸ h2eq)⟩

private theorem IntervalGapOk.lt_of_le {p : ℝ[X]} {I₁ I₂ : RootInterval}
    (hgap : IntervalGapOk p I₁ I₂) {r₁ r₂ : ℝ} (h1 : r₁ ≤ (I₁.upper : ℝ))
    (h2 : (I₂.lower : ℝ) ≤ r₂) (hr₁ : p.IsRoot r₁) : r₁ < r₂ :=
  hgap.elim (fun hlt => by cast_linarith) fun ⟨heq, hnot0⟩ =>
    lt_of_le_of_ne (by cast_linarith) fun h =>
      hnot0 ((show (I₁.upper : ℝ) = r₁ by cast_linarith) ▸ hr₁.eq_zero)

private def IocSpec (cs : List ℚ) (u v : ℚ) (cnt : ℕ) (L : List RootInterval) : Prop :=
  let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
  (∀ I ∈ L, I.IsIsolatingFor pR ∧ u ≤ I.lower ∧ I.upper ≤ v ∧
      (evalCoeffList u (CoeffList.trim cs) = 0 → u < I.lower)) ∧
    L.Pairwise (IntervalGapOk pR) ∧
    L.length = cnt ∧
    ∀ r : ℝ, (u : ℝ) < r → r ≤ (v : ℝ) → pR.IsRoot r →
      ∃ I ∈ L, (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ)

private theorem iocSpec_append {cs : List ℚ} {u m v : ℚ} (hum : u < m) (hmv : m ≤ v)
    {c₁ c₂ : ℕ} {L₁ L₂ : List RootInterval}
    (hL : IocSpec cs u m c₁ L₁) (hR : IocSpec cs m v c₂ L₂) :
    IocSpec cs u v (c₁ + c₂) (L₁ ++ L₂) :=
  ⟨fun I hI => (List.mem_append.mp hI).elim
      (fun h => ⟨(hL.1 I h).1, (hL.1 I h).2.1, (hL.1 I h).2.2.1.trans hmv, (hL.1 I h).2.2.2⟩)
      (fun h => ⟨(hR.1 I h).1, hum.le.trans (hR.1 I h).2.1, (hR.1 I h).2.2.1,
        fun _ => hum.trans_le (hR.1 I h).2.1⟩),
    List.pairwise_append.mpr ⟨hL.2.1, hR.2.1, fun I₁ hI₁ I₂ hI₂ =>
      intervalGapOk_of_mid (hL.1 I₁ hI₁).2.2.1 (hR.1 I₂ hI₂).2.1 fun hm0 =>
        (hR.1 I₂ hI₂).2.2.2 ((eval_rat_eq_zero_iff cs m).mpr hm0)⟩,
    (List.length_append (as := L₁)).trans (congrArg₂ (· + ·) hL.2.2.1 hR.2.2.1),
    fun r hur hrv hrr => (le_or_gt r m).elim
      (fun hrm => (hL.2.2.2 r hur hrm hrr).imp fun _ ⟨hI, h⟩ => ⟨List.mem_append_left _ hI, h⟩)
      (fun hmr => (hR.2.2.2 r hmr hrv hrr).imp fun _ ⟨hI, h⟩ => ⟨List.mem_append_right _ hI, h⟩)⟩

private theorem isolateIoc_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ (fuel depth : ℕ) (u v : ℚ),
      depth + fuel = mignotteBisectionDepth cs →
      u ≤ v →
      (v - u : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ depth →
      IocSpec cs u v
        (sturmVariationsList (sturmSeqList cs) u - sturmVariationsList (sturmSeqList cs) v)
        (isolateIoc (CoeffList.trim cs) (sturmSeqList cs) (mignotteBisectionDepth cs) fuel u v
          (sturmVariationsList (sturmSeqList cs) u) (sturmVariationsList (sturmSeqList cs) v))
  | fuel, depth, u, v, hsum, huv, hwidth => by
    rw [isolateIoc.eq_def]
    dsimp only
    split_ifs with hc0 hc1
    · exact ⟨by simp, List.Pairwise.nil, by rw [hc0, List.length_nil],
        fun _ hur hrv hrr => (no_root_Ioc_of_card_eq_zero hsep huv hc0 hur hrv hrr).elim⟩
    · obtain ⟨hiso, hlow, hup, hstrict, hcov⟩ := refineLeftRoot_spec hsep
        (huv.lt_of_ne fun h => hc0 (h ▸ Nat.sub_self _)) hc1 <|
        hwidth.trans (div_le_self (by positivity)
          (by exact_mod_cast Nat.one_le_pow depth 2 (by omega)))
      exact ⟨List.forall_mem_singleton.mpr ⟨hiso, hlow, hup, hstrict⟩,
        List.pairwise_singleton _ _, hc1.symm,
        fun r hur hrv hrr => ⟨_, List.mem_singleton_self _, hcov r hur hrv hrr⟩⟩
    · rcases fuel with _ | fuel'
      · obtain ⟨α, hα, β, hβ, hne⟩ := Finset.one_lt_card.mp (card_roots_Ioc_eq hsep huv ▸
          (show 1 < sturmVariationsList (sturmSeqList cs) u -
            sturmVariationsList (sturmSeqList cs) v by omega))
        rw [mem_roots_filter_iff hsep] at hα hβ
        exact ((lt_or_gt_of_ne hne).elim
          (fun h => not_two_roots_of_width_le hsep hα.2.2 hβ.2.2 h hα.1.le hβ.2.1 (by omega) hwidth)
          (fun h => not_two_roots_of_width_le hsep hβ.2.2 hα.2.2 h hβ.1.le hα.2.1
            (by omega) hwidth)).elim
      · have huv_lt := huv.lt_of_ne fun h => hc0 (h ▸ Nat.sub_self _)
        have hum := left_lt_add_div_two.mpr huv_lt
        have hmv := (add_div_two_lt_right.mpr huv_lt).le
        exact Nat.sub_add_sub_cancel (sturmVariationsList_antitone hsep hum.le)
            (sturmVariationsList_antitone hsep hmv) ▸
          iocSpec_append hum hmv
            (isolateIoc_spec hsep fuel' (depth + 1) u _ (by omega) hum.le
              (dyadic_half_width_le hwidth).1)
            (isolateIoc_spec hsep fuel' (depth + 1) _ v (by omega) hmv
              (dyadic_half_width_le hwidth).2)

private theorem isRoot_mem_cauchyIoc {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) {r : ℝ}
    (hr : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r) :
    ((-(cauchyBoundNat cs : ℚ) : ℚ) : ℝ) < r ∧ r ≤ ((cauchyBoundNat cs : ℚ) : ℝ) := by
  simpa only [Rat.cast_neg, Rat.cast_natCast] using
    (abs_lt.mp (abs_lt_cauchyBoundNat_of_isRoot hsep.ne_zero hr)).imp id le_of_lt

private theorem isolateRoots_spec_aux {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    let b : ℚ := (cauchyBoundNat cs : ℚ)
    IocSpec cs (-b) b
      (sturmVariationsList (sturmSeqList cs) (-b) - sturmVariationsList (sturmSeqList cs) b)
      (isolateRoots cs) := by
  simpa only [isolateRoots,
    List.isEmpty_eq_false_iff.mpr (mt (CoeffList.trim_eq_nil_iff cs).mp hsep.ne_zero),
    Bool.false_eq_true, ↓reduceIte] using
    isolateIoc_spec hsep (mignotteBisectionDepth cs) 0 (-(cauchyBoundNat cs : ℚ))
      (cauchyBoundNat cs : ℚ) (Nat.zero_add _) (neg_le_self (Nat.cast_nonneg _)) (by simp [two_mul])

/-- Soundness: every rational interval returned by `isolateRoots cs` isolates a unique real root
of `(ofCoeffList cs).map (algebraMap ℚ ℝ)`. -/
theorem isolateRoots_isIsolatingFor {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ I ∈ isolateRoots cs, I.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)) :=
  fun I hI => ((isolateRoots_spec_aux hsep).1 I hI).1

/-- Cauchy enclosure: every interval returned by `isolateRoots cs` lies within
`[-cauchyBoundNat cs, cauchyBoundNat cs]`. -/
theorem isolateRoots_mem_cauchy {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ I ∈ isolateRoots cs,
      -(cauchyBoundNat cs : ℚ) ≤ I.lower ∧ I.upper ≤ (cauchyBoundNat cs : ℚ) :=
  fun I hI =>
    ⟨((isolateRoots_spec_aux hsep).1 I hI).2.1, ((isolateRoots_spec_aux hsep).1 I hI).2.2.1⟩

/-- Ordering: consecutive intervals returned by `isolateRoots cs` satisfy `I₁.upper ≤ I₂.lower`. -/
theorem isolateRoots_pairwise {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    (isolateRoots cs).Pairwise (fun I₁ I₂ => I₁.upper ≤ I₂.lower) :=
  (isolateRoots_spec_aux hsep).2.1.imp fun hgap => hgap.elim le_of_lt (fun h => h.1.le)

/-- Pairwise boundary-gap invariant `IntervalGapOk` across `isolateRoots cs`. -/
theorem isolateRoots_intervalGapOk {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    (isolateRoots cs).Pairwise (IntervalGapOk ((ofCoeffList cs).map (algebraMap ℚ ℝ))) :=
  (isolateRoots_spec_aux hsep).2.1

/-- Completeness: every real root of `(ofCoeffList cs).map (algebraMap ℚ ℝ)` belongs to at least
one isolating interval in `isolateRoots cs`, and that interval is unique in the list. -/
theorem isolateRoots_complete {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) {r : ℝ}
    (hr : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r) :
    ∃! i : Fin (isolateRoots cs).length,
      let I := (isolateRoots cs)[i]
      (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) := by
  obtain ⟨_, hI_mem, hlow, hup⟩ := (isolateRoots_spec_aux hsep).2.2.2 r
    (isRoot_mem_cauchyIoc hsep hr).1 (isRoot_mem_cauchyIoc hsep hr).2 hr
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hI_mem
  have hpw := List.pairwise_iff_getElem.mp (isolateRoots_intervalGapOk hsep)
  exact ⟨⟨k, hk_lt⟩, ⟨hlow, hup⟩, fun j ⟨hj_low, hj_up⟩ => by_contra fun hne =>
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun hlt => ((hpw j.val k j.isLt hk_lt hlt).lt_of_le hj_up hlow hr).false)
      (fun hlt => ((hpw k j.val hk_lt j.isLt hlt).lt_of_le hup hj_low hr).false)⟩

/-- The number of isolating intervals returned by `isolateRoots cs` equals the number of real
roots of `(ofCoeffList cs).map (algebraMap ℚ ℝ)`. -/
theorem isolateRoots_length_eq_card_roots {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    (isolateRoots cs).length =
      ((ofCoeffList cs).map (algebraMap ℚ ℝ)).roots.toFinset.card := by
  rw [(isolateRoots_spec_aux hsep).2.2.1, card_roots_Ioc_eq hsep (neg_le_self (Nat.cast_nonneg _))]
  exact congrArg Finset.card <| Finset.filter_true_of_mem fun _ hr =>
    isRoot_mem_cauchyIoc hsep
      ((mem_roots (Polynomial.map_ne_zero hsep.ne_zero)).mp (Multiset.mem_toFinset.mp hr))

/-- The unique real root inside the `i`-th isolating interval of `isolateRoots cs`. -/
noncomputable def isolatedRoot {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    (i : Fin (isolateRoots cs).length) :
    {r : ℝ // ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r} :=
  let I := (isolateRoots cs)[i]
  let hex := (isolateRoots_isIsolatingFor hsep I (List.getElem_mem i.isLt)).2.exists
  ⟨Classical.choose hex, let ⟨_, _, hroot⟩ := Classical.choose_spec hex; hroot⟩

/-- Membership of `isolatedRoot hsep i` in the `i`-th isolating interval of `isolateRoots cs`. -/
theorem isolatedRoot_mem {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    (i : Fin (isolateRoots cs).length) :
    let I := (isolateRoots cs)[i]
    let r := (isolatedRoot hsep i).val
    (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) :=
  let hex :=
    (isolateRoots_isIsolatingFor hsep (isolateRoots cs)[i] (List.getElem_mem i.isLt)).2.exists
  ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩

/-- The isolated real roots are strictly increasing across `Fin (isolateRoots cs).length`. -/
theorem isolatedRoot_strictMono {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    StrictMono (fun i : Fin (isolateRoots cs).length => (isolatedRoot hsep i).val) := fun i j hij =>
  (List.pairwise_iff_getElem.mp
    (isolateRoots_intervalGapOk hsep) i.val j.val i.isLt j.isLt hij).lt_of_le
    (isolatedRoot_mem hsep i).2 (isolatedRoot_mem hsep j).1 (isolatedRoot hsep i).property

/-- Exact bijection between isolating interval indices `Fin (isolateRoots cs).length` and the set
of real roots `{r : ℝ // ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r}`. -/
theorem isolateRoots_bijective {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    Function.Bijective (isolatedRoot hsep) :=
  ⟨fun _ _ h => (isolatedRoot_strictMono hsep).injective (congrArg Subtype.val h),
    fun ⟨_, hr⟩ =>
      let ⟨i, hi, _⟩ := isolateRoots_complete hsep hr
      ⟨i, Subtype.ext ((isolateRoots_isIsolatingFor hsep _ (List.getElem_mem i.isLt)).2.unique
        ⟨(isolatedRoot_mem hsep i).1, (isolatedRoot_mem hsep i).2, (isolatedRoot hsep i).property⟩
        ⟨hi.1, hi.2, hr⟩)⟩⟩

theorem sturmVariationsList_cauchy_sub_le {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    sturmVariationsList (sturmSeqList cs) (-(cauchyBoundNat cs : ℚ)) -
      sturmVariationsList (sturmSeqList cs) (cauchyBoundNat cs : ℚ) ≤
      (ofCoeffList cs).natDegree :=
  card_roots_Ioc_eq hsep (neg_le_self (Nat.cast_nonneg _)) ▸
    ((Finset.card_filter_le _ _).trans (Polynomial.card_roots_toFinset_le _)).trans_eq
      (Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _)

/-- Soundness for squarefree `ofCoeffList cs`: every interval in `isolateRoots cs` isolates a
unique real root. -/
theorem isolateRoots_isIsolatingFor_of_squarefree {cs : List ℚ}
    (hsq : Squarefree (ofCoeffList cs)) :
    ∀ I ∈ isolateRoots cs, I.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)) :=
  isolateRoots_isIsolatingFor (PerfectField.separable_iff_squarefree.mpr hsq)

/-- Bijection onto real roots for squarefree `ofCoeffList cs`. -/
theorem isolateRoots_bijective_of_squarefree {cs : List ℚ}
    (hsq : Squarefree (ofCoeffList cs)) :
    Function.Bijective (isolatedRoot (PerfectField.separable_iff_squarefree.mpr hsq)) :=
  isolateRoots_bijective (PerfectField.separable_iff_squarefree.mpr hsq)

/-- Real-root isolation for an arbitrary polynomial `p : ℚ[X]` via `Polynomial.coeffsBelow`. -/
noncomputable def isolatePolyRoots (p : ℚ[X]) : List RootInterval :=
  isolateRoots (p.coeffsBelow (p.natDegree + 1))

theorem isolatePolyRoots_eq (p : ℚ[X]) :
    isolatePolyRoots p = isolateRoots (p.coeffsBelow (p.natDegree + 1)) := by
  rfl

theorem polySeparable {p : ℚ[X]} (hsq : Squarefree p) :
    (ofCoeffList (p.coeffsBelow (p.natDegree + 1))).Separable :=
  PerfectField.separable_iff_squarefree.mpr
    ((Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)).symm ▸ hsq)

/-- Soundness for `isolatePolyRoots p` on squarefree `p : ℚ[X]`. -/
theorem isolatePolyRoots_isIsolatingFor {p : ℚ[X]} (hsq : Squarefree p) :
    ∀ I ∈ isolatePolyRoots p, I.IsIsolatingFor (p.map (algebraMap ℚ ℝ)) := by
  simpa only [isolatePolyRoots, Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)]
    using isolateRoots_isIsolatingFor (polySeparable hsq)

/-- Ordering: consecutive intervals in `isolatePolyRoots p` satisfy `I₁.upper ≤ I₂.lower`. -/
theorem isolatePolyRoots_pairwise {p : ℚ[X]} (hsq : Squarefree p) :
    (isolatePolyRoots p).Pairwise (fun I₁ I₂ => I₁.upper ≤ I₂.lower) :=
  isolateRoots_pairwise (polySeparable hsq)

/-- The unique real root of `p.map (algebraMap ℚ ℝ)` inside the `i`-th isolating interval of
`isolatePolyRoots p`. -/
noncomputable def polyIsolatedRoot {p : ℚ[X]} (hsq : Squarefree p)
    (i : Fin (isolatePolyRoots p).length) :
    {r : ℝ // (p.map (algebraMap ℚ ℝ)).IsRoot r} :=
  let r := (isolatedRoot (polySeparable hsq) i).val
  ⟨r, (congrArg (fun q : ℚ[X] => (q.map (algebraMap ℚ ℝ)).IsRoot r)
      (Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree))).mp
      (isolatedRoot (polySeparable hsq) i).property⟩

/-- Membership of `polyIsolatedRoot hsq i` in the `i`-th isolating interval of
`isolatePolyRoots p`. -/
theorem polyIsolatedRoot_mem {p : ℚ[X]} (hsq : Squarefree p)
    (i : Fin (isolatePolyRoots p).length) :
    let I := (isolatePolyRoots p)[i]
    let r := (polyIsolatedRoot hsq i).val
    (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) :=
  isolatedRoot_mem (polySeparable hsq) i

/-- The isolated real roots of `p.map (algebraMap ℚ ℝ)` are strictly increasing across
`Fin (isolatePolyRoots p).length`. -/
theorem polyIsolatedRoot_strictMono {p : ℚ[X]} (hsq : Squarefree p) :
    StrictMono (fun i : Fin (isolatePolyRoots p).length => (polyIsolatedRoot hsq i).val) :=
  isolatedRoot_strictMono (polySeparable hsq)

/-- For any squarefree `p : ℚ[X]`, `polyIsolatedRoot hsq` is a bijection from
`Fin (isolatePolyRoots p).length` onto the real roots of `p.map (algebraMap ℚ ℝ)`. -/
theorem isolatePolyRoots_bijective {p : ℚ[X]} (hsq : Squarefree p) :
    Function.Bijective (polyIsolatedRoot hsq) := by
  refine ⟨fun _ _ h => (polyIsolatedRoot_strictMono hsq).injective (congrArg Subtype.val h),
    fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨i, hi⟩ := (isolateRoots_bijective (polySeparable hsq)).2
    ⟨r, (Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)).symm ▸ hr⟩
  exact ⟨i, Subtype.ext
    (show (isolatedRoot (polySeparable hsq) i).val = _ from congrArg Subtype.val hi)⟩

end Cslib.RealRoot
