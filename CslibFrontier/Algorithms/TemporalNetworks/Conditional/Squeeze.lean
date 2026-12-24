/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Group.OrderIso

/-!
# Shortening the gaps in a finite set of times

`CSTN.squeeze M T` moves the elements of a finite set `T` closer together: every gap between
consecutive elements that is longer than `M` is shortened to `M`, and the least element goes to `0`.
No distance gets longer, and a distance `d` stays at least `min d M`. `Conditional.Horizon`,
`Conditional.StrictHorizon` and `ConditionalUncertainty.Reduction` use it to make a strategy end
early.

## Main definitions

* `CSTN.squeeze`: the new place of an element.

## Main results

* `CSTN.squeeze_le_nsmul`: with `n` elements, everything ends up at `(n - 1) • M` or earlier.
* `CSTN.squeeze_le_add`: a bound on a difference is kept if it is at least `-M`.
* `CSTN.squeeze_congr`: the new place of `t` only depends on the elements before `t`.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Fewer elements of `T` are below its element `p` than below a larger `t`. -/
theorem card_filter_lt_lt_card_filter_lt {G : Type*} [LinearOrder G] {T : Finset G} {p t : G}
    (hp : p ∈ T) (hpt : p < t) : (T.filter (· < p)).card < (T.filter (· < t)).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hpt⟩).mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, hpt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- The time `t` after every gap between consecutive elements of `T` is shortened to at most `M`. -/
noncomputable def squeeze (M : G) (T : Finset G) (t : G) : G :=
  if h : (T.filter (· < t)).Nonempty then
    squeeze M T ((T.filter (· < t)).max' h) + min (t - (T.filter (· < t)).max' h) M
  else 0
termination_by (T.filter (· < t)).card
decreasing_by
  have hp := Finset.mem_filter.mp ((T.filter (· < t)).max'_mem h)
  exact card_filter_lt_lt_card_filter_lt hp.1 hp.2

variable {M : G} {T : Finset G}

/-- The least element goes to `0`. -/
theorem squeeze_eq_zero {t : G} (h : ∀ a ∈ T, t ≤ a) : squeeze M T t = 0 := by
  rw [squeeze, dite_eq_right]
  rintro ⟨a, ha⟩
  have := Finset.mem_filter.mp ha
  exact absurd this.2 (not_lt.mpr (h a this.1))

/-- The element before `t`. -/
private theorem exists_pred {a t : G} (ha : a ∈ T) (hat : a < t) : ∃ p ∈ T, a ≤ p ∧ p < t ∧
    (∀ b ∈ T, b < t → b ≤ p) ∧ squeeze M T t = squeeze M T p + min (t - p) M := by
  have h : (T.filter (· < t)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hat⟩⟩
  have hp := Finset.mem_filter.mp ((T.filter (· < t)).max'_mem h)
  have hle : ∀ b ∈ T, b < t → b ≤ (T.filter (· < t)).max' h := fun b hb hbt =>
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hb, hbt⟩)
  exact ⟨_, hp.1, hle a ha hat, hp.2, hle, by rw [squeeze, dite_eq_left h]⟩

/-- The new place of `t` only depends on the elements before `t`. -/
theorem squeeze_congr {T' : Finset G} {t : G} (h : ∀ a < t, a ∈ T ↔ a ∈ T') :
    squeeze M T t = squeeze M T' t := by
  have hf : T.filter (· < t) = T'.filter (· < t) := by grind
  induction t using squeeze.induct (T := T) with
  | case1 t hne ih =>
    have hp := Finset.mem_filter.mp ((T.filter (· < t)).max'_mem hne)
    rw [squeeze, squeeze.eq_def M T' t]
    simp only [← hf, hne, dite_true]
    rw [ih (fun a ha => h a (ha.trans hp.2)) (by grind)]
  | case2 t hne => rw [squeeze, squeeze.eq_def M T' t, dite_eq_right hne, dite_eq_right (hf ▸ hne)]

variable [IsOrderedAddMonoid G]

/-- Squeezing does not lengthen a distance, and keeps at least `M` of a distance above `M`. -/
private theorem squeeze_sub (hM : 0 ≤ M) {a : G} (ha : a ∈ T) (t : G) (hat : a ≤ t) :
    squeeze M T t - squeeze M T a ≤ t - a ∧ min (t - a) M ≤ squeeze M T t - squeeze M T a := by
  rcases hat.eq_or_lt with rfl | hat
  · simp [hM]
  obtain ⟨p, hp, hap, hpt, -, e⟩ := exists_pred (M := M) ha hat
  have := squeeze_sub hM ha p hap
  have := sub_nonneg.mpr hap
  grind
termination_by (T.filter (· < t)).card
decreasing_by exact card_filter_lt_lt_card_filter_lt hp hpt

/-- Squeezing keeps the order. -/
theorem squeeze_le_squeeze (hM : 0 ≤ M) {a t : G} (ha : a ∈ T) (h : a ≤ t) :
    squeeze M T a ≤ squeeze M T t :=
  sub_nonneg.mp ((le_min (sub_nonneg.mpr h) hM).trans (squeeze_sub hM ha t h).2)

private theorem squeeze_le (hM : 0 ≤ M) (t : G) :
    squeeze M T t ≤ (T.filter (· < t)).card • M := by
  induction t using squeeze.induct (T := T) with
  | case1 t hne ih =>
    have hp := Finset.mem_filter.mp ((T.filter (· < t)).max'_mem hne)
    rw [squeeze, dite_eq_left hne]
    refine (add_le_add ih (min_le_right _ _)).trans ?_
    rw [← succ_nsmul]
    exact nsmul_le_nsmul_left hM (card_filter_lt_lt_card_filter_lt hp.1 hp.2)
  | case2 t hne => rw [squeeze, dite_eq_right hne]; exact nsmul_nonneg hM _

/-- If there are at most `n` elements, they end up at `(n - 1) • M` or earlier. -/
theorem squeeze_le_nsmul (hM : 0 ≤ M) {t : G} (ht : t ∈ T) {n : ℕ} (hn : T.card ≤ n) :
    squeeze M T t ≤ (n - 1) • M :=
  (squeeze_le hM t).trans <| nsmul_le_nsmul_left hM <| Nat.le_sub_one_of_lt <|
    lt_of_lt_of_le (Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)) hn

/-- Squeezing keeps different elements in their order. -/
theorem squeeze_lt_squeeze (hM : 0 < M) {a t : G} (ha : a ∈ T) (h : a < t) :
    squeeze M T a < squeeze M T t :=
  sub_pos.mp ((lt_min (sub_pos.mpr h) hM).trans_le (squeeze_sub hM.le ha t h.le).2)

/-- No element goes below `0`. -/
theorem squeeze_nonneg (hM : 0 ≤ M) {t : G} (ht : t ∈ T) : 0 ≤ squeeze M T t := by
  have h₀ : squeeze M T (T.min' ⟨t, ht⟩) = 0 := squeeze_eq_zero fun b hb => T.min'_le b hb
  exact h₀ ▸ squeeze_le_squeeze hM (T.min'_mem ⟨t, ht⟩) (T.min'_le t ht)

/-- Squeezing keeps a bound on the difference of two elements that is at least `-M`. -/
theorem squeeze_le_add (hM : 0 ≤ M) {a b : G} {w : WithTop G} (ha : a ∈ T) (hb : b ∈ T)
    (hw : ((-M : G) : WithTop G) ≤ w) (h : (b : WithTop G) ≤ (a : WithTop G) + w) :
    ((squeeze M T b : G) : WithTop G) ≤ ((squeeze M T a : G) : WithTop G) + w := by
  cases w with
  | top => simp
  | coe w =>
    have h : b ≤ a + w := by exact_mod_cast h
    suffices squeeze M T b ≤ squeeze M T a + w by exact_mod_cast this
    rcases le_total a b with hle | hle
    · have := (squeeze_sub hM ha _ hle).1
      exact sub_le_iff_le_add'.mp (this.trans (sub_le_iff_le_add'.mpr h))
    · have h₁ := (squeeze_sub hM hb _ hle).2
      have h₂ : -w ≤ a - b := by rwa [neg_le_sub_iff_le_add]
      have h₃ := (le_min h₂ (neg_le.mp (by exact_mod_cast hw))).trans h₁
      rwa [neg_le_sub_iff_le_add] at h₃

end Cslib.Algorithms.TemporalNetworks.CSTN
