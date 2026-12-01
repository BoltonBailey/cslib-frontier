/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.KCenter.HochbaumShmoys
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.NormNum

/-!
# Metric k-supplier: 3-approximation and `3 - ε` hardness gap

In the *k-supplier problem* ([HochbaumShmoys1986]), the metric space separates a finite set `F` of
candidate *facilities* from a finite nonempty set `C` of *clients*. One must choose at most `k`
facilities `S ⊆ F` minimizing `max_{c ∈ C} d(c, S)`. Unlike `k`-center (where `F = C = V`), the
best possible polynomial-time approximation factor for metric `k`-supplier is `3`.

## Contents

1. **Model**: `supplierRadius d C hC S` and `supplierOptimum d F C hC k` in `WithTop α`,
   reusing `centerDist` from `CslibFrontier.Algorithms.Lean.KCenter.Basic` and specializing to
   `optRadius` when `F = C = Finset.univ` (`supplierOptimum_univ`).
2. **Hochbaum–Shmoys `3`-approximation** (`hochbaumShmoysSupplier`): at candidate threshold `r`,
   `supplierThresholdStep` computes the greedy `2r`-packing `T` of clients `C` via
   `thresholdPacking` and picks for each `t ∈ T` a facility `f ∈ F` within distance `r` (failing
   if any `t ∈ T` has no `r`-close facility). If any `S ⊆ F` of size at most `k` covers `C` within
   `r`, then `|T| ≤ k` (by `length_le_card_of_pairwise_lt`) and every `t ∈ T` has an `r`-close
   facility; conversely, every client in `C` lies within `2r` of some `t ∈ T` and hence within
   `3r` of `t`'s chosen facility. Searching over `{d c f | c ∈ C, f ∈ F}` gives a certified
   `3`-approximation (`hochbaumShmoysSupplier_approx`).
3. **Tight `3 - ε` hardness gap** ([HochbaumShmoys1986], generalizing `DominatingSet.lean`): given
   a bipartite incidence relation `R : U → W → Prop` between universe elements `U` (facilities) and
   sets `W` (clients), `hittingDist R` on `U ⊕ W` puts distance `1` on incident facility–client
   pairs, `2` on distinct same-side pairs, and `3` on non-incident facility–client pairs. This is a
   metric (`hittingDist_symm`, `hittingDist_triangle`) whose optimal `k`-supplier radius is at most
   `1` iff a `k`-hitting set exists (`exists_isHittingSet_iff_supplierOptimum_le_one`), and equals
   `3` otherwise (`supplierOptimum_eq_three_of_not_exists_hittingSet`). Consequently, any
   `ρ`-approximate solution with `ρ < 3` decides `k`-Hitting Set
   (`exists_isHittingSet_iff_of_supplierRadius_le_mul`).

## Limitations

The `3`-approximation is a pure Lean function over facility and client lists; no machine-level
Word-RAM running time is certified (tracked in `#9248`). The `3 - ε` hardness section formalizes
the combinatorial gap reduction on bipartite incidence relations, not the encoded NP-hardness
statement (`P = NP` from a polynomial-time `< 3`-approximation).

## Main definitions

* `Cslib.Algorithms.Lean.KCenter.supplierRadius`: `max_{c ∈ C} d(c, S)`.
* `Cslib.Algorithms.Lean.KCenter.supplierOptimum`: optimal `k`-supplier radius over `S ⊆ F`,
  `|S| ≤ k`.
* `Cslib.Algorithms.Lean.KCenter.supplierThresholdStep`: threshold `r` client packing and facility
  selection step.
* `Cslib.Algorithms.Lean.KCenter.hochbaumShmoysSupplier`: parametric threshold `3`-approximation.
* `Cslib.Algorithms.Lean.KCenter.IsHittingSet`: hitting-set predicate for an incidence relation.
* `Cslib.Algorithms.Lean.KCenter.hittingDist`, `hittingFacilities`, `hittingClients`: the
  `{1, 2, 3}` hitting-set metric on `U ⊕ W`.

## Main results

* `supplierRadius_le_coe_iff`, `supplierOptimum_le_iff`, `exists_supplierRadius_eq_supplierOptimum`,
  `supplierOptimum_univ`: core API for the `k`-supplier objective.
* `hochbaumShmoysSupplier_subset`, `card_hochbaumShmoysSupplier_le`,
  `hochbaumShmoysSupplier_approx`: feasibility and `3`-approximation for metric `k`-supplier.
* `hittingDist_symm`, `hittingDist_triangle`: metric axioms for `hittingDist`.
* `exists_isHittingSet_iff_supplierOptimum_le_one`,
  `supplierOptimum_eq_three_of_not_exists_hittingSet`,
  `isHittingSet_of_supplierRadius_le_mul`,
  `exists_isHittingSet_iff_of_supplierRadius_le_mul`: the tight `3 - ε` hardness gap.

## References

* [D. S. Hochbaum and D. B. Shmoys, *A unified approach to approximation algorithms for bottleneck
  problems*][HochbaumShmoys1986]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.2.
-/

public section

namespace Cslib.Algorithms.Lean.KCenter

variable {V α : Type*}

/-! ### The k-supplier objective -/

section Objective

variable [LinearOrder α]

/-- The **k-supplier radius** `max_{c ∈ C} d(c, S)` of a set `S` of facilities serving a nonempty
finite set `C` of clients. It is `⊤` when `S` is empty. -/
@[expose] def supplierRadius (d : V → V → α) (C : Finset V) (hC : C.Nonempty) (S : Finset V) :
    WithTop α :=
  C.sup' hC (centerDist d S)

/-- The **optimal k-supplier radius** `min_{S ⊆ F, |S| ≤ k} supplierRadius d C hC S`. It is `⊤`
when `k = 0` or `F = ∅`. -/
@[expose] def supplierOptimum (d : V → V → α) (F C : Finset V) (hC : C.Nonempty) (k : ℕ) :
    WithTop α :=
  (F.powerset.filter fun S => S.card ≤ k).inf (supplierRadius d C hC)

variable {d : V → V → α} {F C S T : Finset V} {hC : C.Nonempty} {k : ℕ}

theorem supplierRadius_le_iff {r : WithTop α} :
    supplierRadius d C hC S ≤ r ↔ ∀ c ∈ C, centerDist d S c ≤ r := by
  simp only [supplierRadius, Finset.sup'_le_iff]

/-- The supplier radius of `S` is at most `r` iff every client in `C` is within `r` of some
facility in `S`. -/
theorem supplierRadius_le_coe_iff {r : α} :
    supplierRadius d C hC S ≤ (r : WithTop α) ↔ ∀ c ∈ C, ∃ f ∈ S, d c f ≤ r := by
  simp only [supplierRadius_le_iff, centerDist_le_coe_iff]

theorem supplierRadius_lt_iff {r : WithTop α} :
    supplierRadius d C hC S < r ↔ ∀ c ∈ C, centerDist d S c < r := by
  simp only [supplierRadius, Finset.sup'_lt_iff]

theorem centerDist_le_supplierRadius {c : V} (hc : c ∈ C) :
    centerDist d S c ≤ supplierRadius d C hC S :=
  Finset.le_sup' (centerDist d S) hc

/-- Opening additional facilities never increases the supplier radius. -/
theorem supplierRadius_anti (h : S ⊆ T) :
    supplierRadius d C hC T ≤ supplierRadius d C hC S :=
  supplierRadius_le_iff.2 fun c hc =>
    (centerDist_anti h c).trans (centerDist_le_supplierRadius hc)

@[simp] theorem supplierRadius_empty (d : V → V → α) (C : Finset V) (hC : C.Nonempty) :
    supplierRadius d C hC ∅ = ⊤ := by
  obtain ⟨c, hc⟩ := hC
  exact top_unique ((centerDist_empty d c).symm.le.trans (centerDist_le_supplierRadius hc))

/-- Any nonempty set of facilities achieves a finite supplier radius. -/
theorem supplierRadius_lt_top (hS : S.Nonempty) : supplierRadius d C hC S < ⊤ := by
  obtain ⟨f, hf⟩ := hS
  exact supplierRadius_lt_iff.2 fun c _ =>
    (centerDist_le_of_mem hf).trans_lt (WithTop.coe_lt_top _)

theorem supplierOptimum_le_supplierRadius (hSF : S ⊆ F) (hSk : S.card ≤ k) :
    supplierOptimum d F C hC k ≤ supplierRadius d C hC S :=
  Finset.inf_le (f := supplierRadius d C hC)
    (s := F.powerset.filter fun S : Finset V => S.card ≤ k)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSF, hSk⟩)

/-- Some subset of at most `k` facilities attains `supplierOptimum`. -/
theorem exists_supplierRadius_eq_supplierOptimum (d : V → V → α) (F C : Finset V)
    (hC : C.Nonempty) (k : ℕ) :
    ∃ S ⊆ F, S.card ≤ k ∧ supplierRadius d C hC S = supplierOptimum d F C hC k := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_inf (F.powerset.filter fun S => S.card ≤ k)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset F, Nat.zero_le k⟩⟩
    (supplierRadius d C hC)
  have hSf := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 hSf.1, hSf.2, h.symm⟩

theorem supplierOptimum_le_iff {r : WithTop α} :
    supplierOptimum d F C hC k ≤ r ↔ ∃ S ⊆ F, S.card ≤ k ∧ supplierRadius d C hC S ≤ r :=
  ⟨fun h =>
    let ⟨S, hSF, hSk, hSr⟩ := exists_supplierRadius_eq_supplierOptimum d F C hC k
    ⟨S, hSF, hSk, hSr ▸ h⟩,
   fun ⟨_, hSF, hSk, hSr⟩ => (supplierOptimum_le_supplierRadius hSF hSk).trans hSr⟩

theorem le_supplierOptimum_iff {r : WithTop α} :
    r ≤ supplierOptimum d F C hC k ↔ ∀ S ⊆ F, S.card ≤ k → r ≤ supplierRadius d C hC S := by
  simp only [supplierOptimum, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_powerset, and_imp]

@[simp] theorem supplierOptimum_zero (d : V → V → α) (F C : Finset V) (hC : C.Nonempty) :
    supplierOptimum d F C hC 0 = ⊤ := by
  obtain ⟨S, -, hSk, h⟩ := exists_supplierRadius_eq_supplierOptimum d F C hC 0
  simpa [Finset.card_eq_zero.1 (Nat.le_zero.1 hSk)] using h.symm

/-- With at least one available facility and `k ≥ 1`, the optimal supplier radius is finite. -/
theorem supplierOptimum_lt_top (hF : F.Nonempty) (hk : 0 < k) :
    supplierOptimum d F C hC k < ⊤ := by
  obtain ⟨f, hf⟩ := hF
  exact (supplierOptimum_le_supplierRadius (S := {f}) (Finset.singleton_subset_iff.2 hf)
    (Finset.card_singleton f ▸ hk)).trans_lt (supplierRadius_lt_top (Finset.singleton_nonempty f))

/-- When `F = C = Finset.univ`, `supplierOptimum` coincides with the `k`-center `optRadius`. -/
theorem supplierOptimum_univ [Fintype V] [Nonempty V] (d : V → V → α) (k : ℕ) :
    supplierOptimum d Finset.univ Finset.univ Finset.univ_nonempty k = optRadius d k := by
  simp only [supplierOptimum, optRadius, Finset.powerset_univ]
  rfl

end Objective

/-! ### Hochbaum–Shmoys 3-approximation for k-supplier -/

section Approximation

private theorem mapM_find_spec {p : V → V → Bool} {T F S : List V}
    (h : T.mapM (fun t => F.find? (p t)) = some S) :
    S.length = T.length ∧ (∀ f ∈ S, f ∈ F) ∧ ∀ t ∈ T, ∃ f ∈ S, p t f = true := by
  induction T generalizing S with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, by simp⟩
  | cons t T ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f, hf, rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hsub, hcov⟩ := ih hrest
    refine ⟨by simp [hlen], fun x hx => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hxrest
      · exact List.mem_of_find?_eq_some hf
      · exact hsub x hxrest
    · rcases List.mem_cons.1 hu with rfl | huT
      · exact ⟨f, List.mem_cons_self, List.find?_some hf⟩
      · obtain ⟨f', hf', hpf'⟩ := hcov u huT
        exact ⟨f', List.mem_cons_of_mem f hf', hpf'⟩

private theorem exists_mapM_find_of_forall {p : V → V → Bool} {T F : List V}
    (h : ∀ t ∈ T, ∃ f ∈ F, p t f = true) :
    ∃ S, T.mapM (fun t => F.find? (p t)) = some S := by
  induction T with
  | nil => exact ⟨[], rfl⟩
  | cons t T ih =>
    obtain ⟨f, hf, hpf⟩ := h t List.mem_cons_self
    have hne : F.find? (p t) ≠ none := fun hnone =>
      List.find?_eq_none.1 hnone f hf hpf
    obtain ⟨f', hf'⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨S, hS⟩ := ih fun u hu => h u (List.mem_cons_of_mem t hu)
    refine ⟨f' :: S, ?_⟩
    simp only [List.mapM_cons, hf', Option.bind_eq_bind, Option.bind_some, hS, Option.pure_def]

/-- Any finite optimal `k`-supplier radius is attained at some distance `d c f` with `c ∈ C`,
`f ∈ F`. -/
private theorem exists_supplierOptimum_eq_dist [LinearOrder α] {d : V → V → α} {F C : Finset V}
    {hC : C.Nonempty} {k : ℕ} {r : α} (hr : supplierOptimum d F C hC k ≤ (r : WithTop α)) :
    ∃ c ∈ C, ∃ f ∈ F, (d c f : WithTop α) = supplierOptimum d F C hC k := by
  obtain ⟨S, hSF, -, hSopt⟩ := exists_supplierRadius_eq_supplierOptimum d F C hC k
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, supplierRadius_empty] at hSopt
    exact (WithTop.coe_lt_top r).not_ge (hSopt.symm ▸ hr)
  obtain ⟨c, hc, hcsup⟩ := Finset.exists_mem_eq_sup' hC (centerDist d S)
  obtain ⟨f, hf, hfinf⟩ := Finset.exists_mem_eq_inf S hSne (fun f => (d c f : WithTop α))
  exact ⟨c, hc, f, hSF hf, by rw [← hfinf, ← centerDist, ← hcsup, ← supplierRadius, hSopt]⟩

variable [LinearOrder α] [Semiring α]

/-- Threshold `r` step of Hochbaum–Shmoys for `k`-supplier ([HochbaumShmoys1986]): compute a
greedy `2r`-packing `T` of the clients `C`, and pick for each `t ∈ T` the first facility `f ∈ F`
with `d t f ≤ r`. Returns `none` if some `t ∈ T` has no `r`-close facility in `F`. -/
@[expose] def supplierThresholdStep (d : V → V → α) (F C : List V) (r : α) : Option (List V) :=
  (thresholdPacking d r C).mapM fun t => F.find? fun f => decide (d t f ≤ r)

/-- **Hochbaum–Shmoys parametric threshold `3`-approximation for metric `k`-supplier**
([HochbaumShmoys1986]): searches all client–facility distances `d c f` (`c ∈ C`, `f ∈ F`) for the
smallest threshold `r` at which `supplierThresholdStep d F C r` succeeds with at most `k`
facilities, returning that facility set (or `∅` if none is feasible). -/
@[expose] def hochbaumShmoysSupplier [DecidableEq V] (d : V → V → α) (F C : List V) (k : ℕ) :
    Finset V :=
  match ((C.flatMap fun c => F.map fun f => d c f).filterMap fun r =>
      (supplierThresholdStep d F C r).bind fun S =>
        if S.toFinset.card ≤ k then some (r, S.toFinset) else none).argmin Prod.fst with
  | some (_, S) => S
  | none => ∅

private theorem hochbaumShmoysSupplier_spec [DecidableEq V] (d : V → V → α) (F C : List V)
    (k : ℕ) :
    hochbaumShmoysSupplier d F C k ⊆ F.toFinset ∧ (hochbaumShmoysSupplier d F C k).card ≤ k := by
  unfold hochbaumShmoysSupplier
  cases hm : ((C.flatMap fun c => F.map fun f => d c f).filterMap fun r =>
      (supplierThresholdStep d F C r).bind fun S =>
        if S.toFinset.card ≤ k then some (r, S.toFinset) else none).argmin Prod.fst with
  | none => exact ⟨Finset.empty_subset _, Nat.zero_le k⟩
  | some p =>
    obtain ⟨r, S⟩ := p
    have hmem := List.mem_filterMap.1 (List.argmin_mem (m := (r, S)) (by rw [hm]; rfl))
    obtain ⟨r', -, hbind⟩ := hmem
    simp only [Option.bind_eq_some_iff] at hbind
    obtain ⟨L, hstep, hite⟩ := hbind
    split_ifs at hite with hle
    cases hite
    exact ⟨fun f hf => List.mem_toFinset.2 ((mapM_find_spec hstep).2.1 f (List.mem_toFinset.1 hf)),
      hle⟩

/-- **Feasibility (subset)**: every facility chosen by `hochbaumShmoysSupplier` belongs to `F`. -/
theorem hochbaumShmoysSupplier_subset [DecidableEq V] (d : V → V → α) (F C : List V) (k : ℕ) :
    hochbaumShmoysSupplier d F C k ⊆ F.toFinset :=
  (hochbaumShmoysSupplier_spec d F C k).1

/-- **Feasibility (cardinality)**: `hochbaumShmoysSupplier` opens at most `k` facilities. -/
theorem card_hochbaumShmoysSupplier_le [DecidableEq V] (d : V → V → α) (F C : List V) (k : ℕ) :
    (hochbaumShmoysSupplier d F C k).card ≤ k :=
  (hochbaumShmoysSupplier_spec d F C k).2

/-- **Hochbaum–Shmoys threshold algorithm is a 3-approximation for metric `k`-supplier**
([HochbaumShmoys1986]): on any symmetric distance satisfying the triangle inequality over a
linearly ordered cancelative semiring (`ℕ`, `ℚ`, `ℝ`, …), the returned facility set has supplier
radius at most `3 * r` for every bound `r` on the optimal `k`-supplier radius. -/
theorem hochbaumShmoysSupplier_approx [IsOrderedCancelAddMonoid α] [DecidableEq V]
    {d : V → V → α} (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {F C : List V} (hC : C.toFinset.Nonempty) {k : ℕ} {r : α}
    (hr : supplierOptimum d F.toFinset C.toFinset hC k ≤ (r : WithTop α)) :
    supplierRadius d C.toFinset hC (hochbaumShmoysSupplier d F C k) ≤
      ((3 * r : α) : WithTop α) := by
  obtain ⟨c₀, hc₀, f₀, hf₀, hopt⟩ := exists_supplierOptimum_eq_dist hr
  set rOpt : α := d c₀ f₀
  have hrOpt_le : rOpt ≤ r := WithTop.coe_le_coe.1 (hopt.trans_le hr)
  obtain ⟨Sopt, hSoptF, hSopt_card, hSopt_rad⟩ := supplierOptimum_le_iff.1 hopt.symm.le
  rw [supplierRadius_le_coe_iff] at hSopt_rad
  have hexStep : ∃ L, supplierThresholdStep d F C rOpt = some L := by
    refine exists_mapM_find_of_forall fun t ht => ?_
    obtain ⟨f, hfS, htf⟩ :=
      hSopt_rad t (List.mem_toFinset.2 (thresholdPacking_subset d rOpt C t ht))
    exact ⟨f, List.mem_toFinset.1 (hSoptF hfS), decide_eq_true htf⟩
  obtain ⟨Lopt, hLopt⟩ := hexStep
  have hLopt_card : Lopt.toFinset.card ≤ k := by
    have hlen := (mapM_find_spec hLopt).1
    have hpack : (thresholdPacking d rOpt C).length ≤ Sopt.card :=
      length_le_card_of_pairwise_lt hsymm htri
        (fun t ht => hSopt_rad t (List.mem_toFinset.2 (thresholdPacking_subset d rOpt C t ht)))
        (pairwise_thresholdPacking d rOpt C)
    exact (List.toFinset_card_le _).trans (hlen.le.trans (hpack.trans hSopt_card))
  have hcand : rOpt ∈ C.flatMap fun c => F.map fun f => d c f :=
    List.mem_flatMap.2 ⟨c₀, List.mem_toFinset.1 hc₀,
      List.mem_map.2 ⟨f₀, List.mem_toFinset.1 hf₀, rfl⟩⟩
  have hfeas : (rOpt, Lopt.toFinset) ∈
      (C.flatMap fun c => F.map fun f => d c f).filterMap fun t =>
        (supplierThresholdStep d F C t).bind fun S =>
          if S.toFinset.card ≤ k then some (t, S.toFinset) else none := by
    refine List.mem_filterMap.2 ⟨rOpt, hcand, ?_⟩
    simp only [hLopt, Option.bind_some, hLopt_card, ↓reduceIte]
  unfold hochbaumShmoysSupplier
  cases hm : ((C.flatMap fun c => F.map fun f => d c f).filterMap fun t =>
      (supplierThresholdStep d F C t).bind fun S =>
        if S.toFinset.card ≤ k then some (t, S.toFinset) else none).argmin Prod.fst with
  | none =>
    exact absurd (List.argmin_eq_none.1 hm) (List.ne_nil_of_mem hfeas)
  | some p =>
    obtain ⟨rStar, SStar⟩ := p
    have hmin_mem := List.argmin_mem (m := (rStar, SStar)) (by rw [hm]; rfl)
    have hrStar_le : rStar ≤ r :=
      (List.le_of_mem_argmin hfeas (by rw [hm]; rfl)).trans hrOpt_le
    obtain ⟨r', -, hbind⟩ := List.mem_filterMap.1 hmin_mem
    simp only [Option.bind_eq_some_iff] at hbind
    obtain ⟨LStar, hstep, hite⟩ := hbind
    split_ifs at hite with hle
    cases hite
    have hcov := (mapM_find_spec hstep).2.2
    have h2r : 2 * rStar ≤ 2 * r := by
      rw [two_mul, two_mul]
      exact add_le_add hrStar_le hrStar_le
    have h3r : (3 : α) * r = 2 * r + r := by
      have h3 : (3 : α) = 2 + 1 := by norm_num
      rw [h3, add_mul, one_mul]
    refine supplierRadius_le_coe_iff.2 fun c hc => ?_
    rcases thresholdPacking_cover_or_mem d rStar C (List.mem_toFinset.1 hc) with hcT | ⟨t, ht, hct⟩
    · obtain ⟨f, hfL, hcf⟩ := hcov c hcT
      have hcf_le : d c f ≤ r := (of_decide_eq_true hcf).trans hrStar_le
      have hcc0 : 0 ≤ d c c := by
        have htri_cc : 0 + d c c ≤ d c c + d c c := by
          rw [zero_add]
          exact htri c c c
        exact le_of_add_le_add_right htri_cc
      have h2r0 : 0 ≤ 2 * r :=
        hcc0.trans ((htri c f c).trans (two_mul r ▸ add_le_add hcf_le (hsymm f c ▸ hcf_le)))
      refine ⟨f, List.mem_toFinset.2 hfL, ?_⟩
      rw [h3r]
      exact hcf_le.trans (by simpa [zero_add] using add_le_add_right h2r0 r)
    · obtain ⟨f, hfL, htf⟩ := hcov t ht
      refine ⟨f, List.mem_toFinset.2 hfL, ?_⟩
      rw [h3r]
      exact (htri c t f).trans (add_le_add (hct.trans h2r)
        ((of_decide_eq_true htf).trans hrStar_le))

end Approximation

/-! ### Tight `3 - ε` hardness gap via Hitting Set -/

section HardnessGap

variable {U W : Type*}

/-- A set `H` of elements in `U` is a **hitting set** for an incidence relation `R : U → W → Prop`
when every set `w : W` is incident to some `u ∈ H`. -/
@[expose] def IsHittingSet (R : U → W → Prop) (H : Set U) : Prop :=
  ∀ w, ∃ u ∈ H, R u w

instance [Fintype W] {R : U → W → Prop} [DecidableRel R] (H : Finset U) :
    Decidable (IsHittingSet R (H : Set U)) :=
  decidable_of_iff (∀ w : W, ∃ u ∈ H, R u w)
    (by simp only [IsHittingSet, Finset.mem_coe])

instance [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {R : U → W → Prop} [DecidableRel R] (S : Finset (U ⊕ W)) :
    Decidable (IsHittingSet R {u | Sum.inl u ∈ S}) :=
  decidable_of_iff (∀ w : W, ∃ u : U, Sum.inl u ∈ S ∧ R u w)
    (by simp only [IsHittingSet, Set.mem_ofPred_eq])

/-- The `{1, 2, 3}` **hitting-set distance** ([HochbaumShmoys1986]) on `U ⊕ W` associated to a
bipartite incidence relation `R : U → W → Prop`: `0` on identical points, `1` on incident
facility–client pairs, `2` on distinct same-side pairs, and `3` on non-incident facility–client
pairs. -/
@[expose] def hittingDist [Semiring α] (R : U → W → Prop)
    [DecidableEq U] [DecidableEq W] [DecidableRel R] : U ⊕ W → U ⊕ W → α
  | .inl u₁, .inl u₂ => if u₁ = u₂ then 0 else 2
  | .inr w₁, .inr w₂ => if w₁ = w₂ then 0 else 2
  | .inl u, .inr w => if R u w then 1 else 3
  | .inr w, .inl u => if R u w then 1 else 3

/-- The set of facility vertices `.inl u` in `U ⊕ W`. -/
@[expose] def hittingFacilities (U W : Type*) [Fintype U] : Finset (U ⊕ W) :=
  Finset.univ.map Function.Embedding.inl

/-- The set of client vertices `.inr w` in `U ⊕ W`. -/
@[expose] def hittingClients (U W : Type*) [Fintype W] : Finset (U ⊕ W) :=
  Finset.univ.map Function.Embedding.inr

theorem hittingClients_nonempty [Fintype W] [Nonempty W] :
    (hittingClients U W).Nonempty := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨Sum.inr w, Finset.mem_map.2 ⟨w, Finset.mem_univ w, rfl⟩⟩

theorem hittingDist_symm [Semiring α] {R : U → W → Prop}
    [DecidableEq U] [DecidableEq W] [DecidableRel R] (x y : U ⊕ W) :
    hittingDist (α := α) R x y = hittingDist R y x := by
  cases x <;> cases y <;> simp only [hittingDist, eq_comm]

variable [Semiring α] [LinearOrder α] [IsStrictOrderedRing α]
  [DecidableEq U] [DecidableEq W] {R : U → W → Prop} [DecidableRel R]

theorem hittingDist_triangle (x y z : U ⊕ W) :
    hittingDist (α := α) R x z ≤ hittingDist R x y + hittingDist R y z := by
  cases x <;> cases y <;> cases z <;> simp only [hittingDist] <;>
    split_ifs <;> first | (subst_vars; simp_all) | norm_num

private theorem hittingDist_inr_inl_le_one_iff {w : W} {u : U} :
    hittingDist (α := α) R (.inr w) (.inl u) ≤ 1 ↔ R u w := by
  simp only [hittingDist]
  split_ifs <;> simp_all

private theorem hittingDist_inr_inl_lt_three_iff {w : W} {u : U} :
    hittingDist (α := α) R (.inr w) (.inl u) < 3 ↔ R u w := by
  simp only [hittingDist]
  split_ifs <;> simp_all

private theorem hittingDist_inr_inl_le_three (w : W) (u : U) :
    hittingDist (α := α) R (.inr w) (.inl u) ≤ 3 := by
  simp only [hittingDist]
  split_ifs <;> norm_num

variable [Fintype U] [Fintype W] [Nonempty W]

/-- A subset `S` of facilities achieves radius at most `1` in `hittingDist R` exactly when its
elements form a hitting set for `R`. -/
theorem supplierRadius_hittingDist_le_one_iff {S : Finset (U ⊕ W)}
    (hSF : S ⊆ hittingFacilities U W) :
    supplierRadius (hittingDist (α := α) R) (hittingClients U W) hittingClients_nonempty S ≤
        (1 : α) ↔
      IsHittingSet R {u | Sum.inl u ∈ S} := by
  rw [supplierRadius_le_coe_iff]
  constructor
  · intro h w
    obtain ⟨f, hfS, hwf⟩ := h (.inr w) (Finset.mem_map.2 ⟨w, Finset.mem_univ w, rfl⟩)
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 (hSF hfS)
    exact ⟨u, hfS, hittingDist_inr_inl_le_one_iff.1 hwf⟩
  · intro h c hc
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨u, huS, huw⟩ := h w
    exact ⟨.inl u, huS, hittingDist_inr_inl_le_one_iff.2 huw⟩

/-- Because client–facility distances in `hittingDist R` take only values `1` and `3`, radius
strictly below `3` is also equivalent to being a hitting set. -/
theorem supplierRadius_hittingDist_lt_three_iff {S : Finset (U ⊕ W)}
    (hSF : S ⊆ hittingFacilities U W) :
    supplierRadius (hittingDist (α := α) R) (hittingClients U W) hittingClients_nonempty S <
        (3 : α) ↔
      IsHittingSet R {u | Sum.inl u ∈ S} := by
  rw [supplierRadius_lt_iff]
  constructor
  · intro h w
    obtain ⟨f, hfS, hwf⟩ := centerDist_lt_coe_iff.1
      (h (.inr w) (Finset.mem_map.2 ⟨w, Finset.mem_univ w, rfl⟩))
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 (hSF hfS)
    exact ⟨u, hfS, hittingDist_inr_inl_lt_three_iff.1 hwf⟩
  · intro h c hc
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨u, huS, huw⟩ := h w
    exact centerDist_lt_coe_iff.2 ⟨.inl u, huS, hittingDist_inr_inl_lt_three_iff.2 huw⟩

/-- **Hitting sets are `k`-supplier solutions of radius `1`** ([HochbaumShmoys1986]): a
`k`-hitting set for `R` exists iff the optimal `k`-supplier radius of `hittingDist R` is at
most `1`. -/
theorem exists_isHittingSet_iff_supplierOptimum_le_one {k : ℕ} :
    (∃ H : Finset U, H.card ≤ k ∧ IsHittingSet R (H : Set U)) ↔
      supplierOptimum (hittingDist (α := α) R) (hittingFacilities U W) (hittingClients U W)
        hittingClients_nonempty k ≤ (1 : α) := by
  rw [supplierOptimum_le_iff]
  constructor
  · rintro ⟨H, hHk, hH⟩
    refine ⟨H.map Function.Embedding.inl, ?_, (Finset.card_map _).trans_le hHk, ?_⟩
    · intro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_map.2 ⟨u, Finset.mem_univ u, rfl⟩
    · refine (supplierRadius_hittingDist_le_one_iff (fun x hx => ?_)).2 fun w => ?_
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_map.2 ⟨u, Finset.mem_univ u, rfl⟩
      · obtain ⟨u, huH, huw⟩ := hH w
        exact ⟨u, Finset.mem_map.2 ⟨u, huH, rfl⟩, huw⟩
  · rintro ⟨S, hSF, hSk, hS1⟩
    have hhit := (supplierRadius_hittingDist_le_one_iff hSF).1 hS1
    let H : Finset U := Finset.univ.filter fun u => Sum.inl u ∈ S
    have hHmap : H.map Function.Embedding.inl ⊆ S := by
      intro x hx
      obtain ⟨u, huH, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 huH).2
    refine ⟨H, ?_, fun w => ?_⟩
    · exact (Finset.card_map Function.Embedding.inl).symm.trans_le
        ((Finset.card_le_card hHmap).trans hSk)
    · obtain ⟨u, huS, huw⟩ := hhit w
      exact ⟨u, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ u, huS⟩), huw⟩

/-- **NO-instance radius is `3`** ([HochbaumShmoys1986]): when `U` is nonempty, `k ≥ 1`, and no
`k`-hitting set for `R` exists, the optimal `k`-supplier radius of `hittingDist R` is `3`. -/
theorem supplierOptimum_eq_three_of_not_exists_hittingSet [Nonempty U] {k : ℕ} (hk : 0 < k)
    (h : ¬ ∃ H : Finset U, H.card ≤ k ∧ IsHittingSet R (H : Set U)) :
    supplierOptimum (hittingDist (α := α) R) (hittingFacilities U W) (hittingClients U W)
      hittingClients_nonempty k = (3 : α) := by
  refine le_antisymm ?_ (le_supplierOptimum_iff.2 fun S hSF hSk => not_lt.1 fun hlt => ?_)
  · obtain ⟨u⟩ := ‹Nonempty U›
    refine supplierOptimum_le_iff.2 ⟨{.inl u}, ?_, by simpa using Nat.succ_le_of_lt hk, ?_⟩
    · exact Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨u, Finset.mem_univ u, rfl⟩)
    · refine supplierRadius_le_coe_iff.2 fun c hc => ?_
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hc
      exact ⟨.inl u, Finset.mem_singleton_self _, hittingDist_inr_inl_le_three w u⟩
  · have hhit := (supplierRadius_hittingDist_lt_three_iff hSF).1 hlt
    exact h (exists_isHittingSet_iff_supplierOptimum_le_one (α := α).2
      (supplierOptimum_le_iff.2 ⟨S, hSF, hSk,
        (supplierRadius_hittingDist_le_one_iff hSF).2 hhit⟩))

/-- **The `3 - ε` hardness gap for metric `k`-supplier** ([HochbaumShmoys1986]): if a
`k`-hitting set exists, then any `ρ`-approximate facility set `S ⊆ hittingFacilities U W` with
`ρ < 3` is a hitting set. -/
theorem isHittingSet_of_supplierRadius_le_mul {k : ℕ} {ρ : α} {S : Finset (U ⊕ W)}
    (hρ : ρ < 3) (hSF : S ⊆ hittingFacilities U W)
    (happrox : ∀ r : α,
      supplierOptimum (hittingDist (α := α) R) (hittingFacilities U W) (hittingClients U W)
        hittingClients_nonempty k ≤ (r : WithTop α) →
      supplierRadius (hittingDist (α := α) R) (hittingClients U W) hittingClients_nonempty S ≤
        ((ρ * r : α) : WithTop α))
    (hhit : ∃ H : Finset U, H.card ≤ k ∧ IsHittingSet R (H : Set U)) :
    IsHittingSet R {u | Sum.inl u ∈ S} := by
  have h1 := happrox 1 (exists_isHittingSet_iff_supplierOptimum_le_one.1 hhit)
  rw [mul_one] at h1
  exact (supplierRadius_hittingDist_lt_three_iff hSF).1
    (h1.trans_lt (WithTop.coe_lt_coe.2 hρ))

/-- **A `ρ`-approximation with `ρ < 3` decides `k`-Hitting Set** ([HochbaumShmoys1986]): if
`S ⊆ hittingFacilities U W` has at most `k` facilities and is `ρ`-approximate with `ρ < 3`, then a
`k`-hitting set exists iff `S` itself is a hitting set. -/
theorem exists_isHittingSet_iff_of_supplierRadius_le_mul {k : ℕ} {ρ : α} {S : Finset (U ⊕ W)}
    (hρ : ρ < 3) (hSF : S ⊆ hittingFacilities U W) (hSk : S.card ≤ k)
    (happrox : ∀ r : α,
      supplierOptimum (hittingDist (α := α) R) (hittingFacilities U W) (hittingClients U W)
        hittingClients_nonempty k ≤ (r : WithTop α) →
      supplierRadius (hittingDist (α := α) R) (hittingClients U W) hittingClients_nonempty S ≤
        ((ρ * r : α) : WithTop α)) :
    (∃ H : Finset U, H.card ≤ k ∧ IsHittingSet R (H : Set U)) ↔
      IsHittingSet R {u | Sum.inl u ∈ S} := by
  refine ⟨isHittingSet_of_supplierRadius_le_mul hρ hSF happrox, fun h => ?_⟩
  exact exists_isHittingSet_iff_supplierOptimum_le_one (α := α).2
    (supplierOptimum_le_iff.2 ⟨S, hSF, hSk, (supplierRadius_hittingDist_le_one_iff hSF).2 h⟩)

end HardnessGap

end Cslib.Algorithms.Lean.KCenter
