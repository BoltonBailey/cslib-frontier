/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# A horizon that is always long enough

If a conditional network with `n` time-points has a viable dynamic strategy at all, it has one that
ends by `(n - 1) • M`, where no constraint has a bound below `-M`. So if the times are Archimedean,
there is a strategy if and only if the rules of `Conditional.Propagation` give no contradiction for
such a horizon.

The proof changes a given strategy. In every scenario, a gap between consecutive times that is
longer than `M` is shortened to `M`. A constraint that asks for a delay asks for at most `M`, so it
still holds, and no distance gets longer. Everything observed before a time-point is still observed
before it, so the strategy is still dynamic.

## Relation to the source

[CairoHunsbergerPosenatoRizzi2017][CairoHunsbergerPosenatoRizzi2017], Lemma 17, has the horizon
`n * M` for rational bounds, and conjectures it for real ones. It differs as follows.

* The lemma is for the definition of a dynamic strategy in which an observation can only be used
  later. Here it can be used at the same time, as in
  [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler].
* The source also allows labels on time-points, and times before `0`. Here only constraints have
  labels, and all times are at least `0`.
* Bounds and times lie in any linearly ordered commutative group, for example the real numbers.
* The source looks at the bounds that its rules derive. The proof here does not use the rules.
* The horizon is `(n - 1) • M` or any later one. An example shows that an earlier one can be too
  early.

## Main results

* `CSTN.isDynamicallyConsistent_iff_exists`: the horizon makes no difference if it is long enough.
* `CSTN.exists_isDynamicallyConsistent_iff`: there is a strategy if and only if the rules
  give no contradiction for such a horizon.

## References

* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Lemma 17.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {V P G : Type*} [AddCommGroup G] [LinearOrder G]

private theorem card_filter_lt {G : Type*} [LinearOrder G] {T : Finset G} {p t : G} (hp : p ∈ T)
    (hpt : p < t) : (T.filter (· < p)).card < (T.filter (· < t)).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hpt⟩).mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, hpt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- The time `t` after every gap between consecutive elements of `T` is shortened to at most `M`. -/
private noncomputable def squeeze (M : G) (T : Finset G) (t : G) : G :=
  if h : (T.filter (· < t)).Nonempty then
    squeeze M T ((T.filter (· < t)).max' h) + min (t - (T.filter (· < t)).max' h) M
  else 0
termination_by (T.filter (· < t)).card
decreasing_by
  have hp := Finset.mem_filter.mp ((T.filter (· < t)).max'_mem h)
  exact card_filter_lt hp.1 hp.2

variable {M : G} {T : Finset G}

private theorem squeeze_eq_zero {t : G} (h : ∀ a ∈ T, t ≤ a) : squeeze M T t = 0 := by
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

private theorem squeeze_congr {T' : Finset G} {t : G} (h : ∀ a < t, a ∈ T ↔ a ∈ T') :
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
decreasing_by exact card_filter_lt hp hpt

private theorem squeeze_mono (hM : 0 ≤ M) {a t : G} (ha : a ∈ T) (h : a ≤ t) :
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
    exact nsmul_le_nsmul_left hM (card_filter_lt hp.1 hp.2)
  | case2 t hne => rw [squeeze, dite_eq_right hne]; exact nsmul_nonneg hM _

/-- Squeezing every scenario of a strategy keeps it viable and dynamic. -/
private theorem IsDynamicallyConsistent.squeeze [Fintype V] {N : CSTN V P G}
    (hN : Function.Injective N.obs) {h M : G} (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l)
    (hc : N.IsDynamicallyConsistent h) :
    N.IsDynamicallyConsistent ((Fintype.card V - 1) • M) := by
  classical
  obtain ⟨σ, hv, hσ⟩ := hc
  let T : (P → Bool) → Finset G := fun s => Finset.univ.image (σ.time s)
  have hT : ∀ s x, σ.time s x ∈ T s := fun s x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have h₀ : ∀ s, CSTN.squeeze M (T s) 0 = 0 := fun s => squeeze_eq_zero (by
    simp only [T, Finset.mem_image]
    rintro _ ⟨x, -, rfl⟩
    exact hv.nonneg s x)
  have hmono : ∀ s x y, σ.time s x ≤ σ.time s y →
      CSTN.squeeze M (T s) (σ.time s x) ≤ CSTN.squeeze M (T s) (σ.time s y) := fun s x y h =>
    squeeze_mono hM (hT s x) h
  -- An observation made at an earlier time than `y` has an earlier position.
  have hpos : ∀ s p y, σ.time s (N.obs p) < σ.time s y → (σ.order s p : ℕ∞) < N.pos σ s y :=
    fun s p y hlt => (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mp <| le_iInf₂ fun q hq => by
      subst hq
      exact_mod_cast hσ.coherent s p q hlt
  -- If the scenarios agree on what is observed before `x`, they agree on what is executed before.
  have past : ∀ s₁ s₂ x, (∀ p, N.Before σ (σ.time s₁ x) (N.pos σ s₁ x) s₁ p → s₂ p = s₁ p) →
      ∀ y, σ.time s₁ y < σ.time s₁ x → σ.time s₂ y = σ.time s₁ y := fun s₁ s₂ x hs y hy =>
    hσ.time_eq hN fun p hp => hs p ⟨hp.1.trans hy.le, hpos _ _ _ (hp.1.trans_lt hy)⟩
  refine ⟨⟨fun s x => CSTN.squeeze M (T s) (σ.time s x), σ.order⟩, ⟨fun s => ?_, fun s x => ?_,
    fun s x => ?_, fun s x y l hl => ?_⟩, ⟨hσ.injective, fun s p q hpq => hσ.coherent s p q ?_,
    fun s₁ s₂ x hx => ?_⟩⟩
  · simp only [hv.zero, h₀]
  · have := hmono s N.zero x (hv.zero s ▸ hv.nonneg s x)
    rwa [hv.zero, h₀] at this
  · refine (squeeze_le hM _).trans (nsmul_le_nsmul_left hM (Nat.le_sub_one_of_lt ?_))
    refine lt_of_lt_of_le (Finset.card_lt_card (Finset.filter_ssubset.mpr
      ⟨_, hT s x, lt_irrefl _⟩)) Finset.card_image_le
  · have hm := hv.meets s x y l hl
    cases hcon : N.con x y l with
    | top => simp
    | coe w =>
      rw [hcon] at hm
      have hm : σ.time s y ≤ σ.time s x + w := by exact_mod_cast hm
      suffices CSTN.squeeze M (T s) (σ.time s y) ≤ CSTN.squeeze M (T s) (σ.time s x) + w by
        exact_mod_cast this
      rcases le_total (σ.time s x) (σ.time s y) with hle | hle
      · have := (squeeze_sub hM (hT s x) _ hle).1
        exact sub_le_iff_le_add'.mp (this.trans (sub_le_iff_le_add'.mpr hm))
      · have h₁ := (squeeze_sub hM (hT s y) _ hle).2
        have h₂ : -w ≤ σ.time s x - σ.time s y := by
          rw [neg_le_sub_iff_le_add]; exact hm
        have h₄ : -w ≤ M := neg_le.mp (by exact_mod_cast hcon ▸ hw x y l)
        have h₃ := (le_min h₂ h₄).trans h₁
        rwa [neg_le_sub_iff_le_add] at h₃
  · exact lt_of_not_ge fun hle => absurd hpq (not_lt.mpr (hmono s _ _ hle))
  · have hs : ∀ p, N.Before σ (σ.time s₁ x) (N.pos σ s₁ x) s₁ p → s₂ p = s₁ p := fun p hp => by
      have : (p, s₁ p) ∈ N.history ⟨fun s x => CSTN.squeeze M (T s) (σ.time s x), σ.order⟩
          (CSTN.squeeze M (T s₁) (σ.time s₁ x)) (N.pos σ s₁ x) s₁ :=
        ⟨rfl, hmono s₁ _ _ hp.1, hp.2⟩
      have this := (Set.ext_iff.mp hx (p, s₁ p)).mp this
      exact this.1.symm
    have heq := hσ.dynamic s₁ s₂ x (hσ.history_eq hN hs)
    have hs' : ∀ p, N.Before σ (σ.time s₂ x) (N.pos σ s₂ x) s₂ p → s₁ p = s₂ p := fun p hp => by
      rw [heq.1, heq.2] at hp
      have := (Set.ext_iff.mp (hσ.history_eq hN hs) (p, s₂ p)).mpr ⟨rfl, hp⟩
      exact this.1.symm
    refine ⟨?_, heq.2⟩
    change CSTN.squeeze M (T s₂) (σ.time s₂ x) = CSTN.squeeze M (T s₁) (σ.time s₁ x)
    rw [heq.1]
    refine squeeze_congr fun a ha => ?_
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, past s₂ s₁ x hs' y (heq.1 ▸ ha)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, past s₁ s₂ x hs y ha⟩

variable {N : CSTN V P G} {H M : G}

/-- **A long enough horizon makes no difference.** If no constraint has a bound below `-M`, a
network with `n` time-points that has a viable dynamic strategy has one that ends by
`(n - 1) • M`. -/
theorem isDynamicallyConsistent_iff_exists [Finite V] (hN : Function.Injective N.obs) (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Nat.card V - 1) • M ≤ H) :
    N.IsDynamicallyConsistent H ↔ ∃ h, N.IsDynamicallyConsistent h := by
  refine ⟨fun hc => ⟨H, hc⟩, fun ⟨h, hc⟩ => ?_⟩
  have := Fintype.ofFinite V
  obtain ⟨σ, hv, hσ⟩ := hc.squeeze hN hM hw
  rw [Nat.card_eq_fintype_card] at hH
  exact ⟨σ, ⟨hv.zero, hv.nonneg, fun s x => (hv.le s x).trans hH, hv.meets⟩, hσ⟩

/-- **The rules characterize when there is a strategy,** if they are used with a horizon that is
long enough. -/
theorem exists_isDynamicallyConsistent_iff [Archimedean G] [Finite V] [DecidableEq P]
    (hN : Function.Injective N.obs) (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Nat.card V - 1) • M ≤ H) :
    (∃ h, N.IsDynamicallyConsistent h) ↔ ¬ N.HasContradiction H :=
  (isDynamicallyConsistent_iff_exists hN hM hw hH).symm.trans (isDynamicallyConsistent_iff hN)

/-- `true` has to come at least `1` after `false`. Here `(n - 1) • M` is `1`. -/
private def delay : CSTN Bool Empty ℤ where
  zero := false
  obs := Empty.elim
  con x y _ := if x = true ∧ y = false then ((-1 : ℤ) : WithTop ℤ) else ⊤

/-- The horizon `1` is enough. -/
private example : delay.IsDynamicallyConsistent 1 := by
  refine ⟨⟨fun _ x => if x then 1 else 0, nofun⟩, ⟨fun _ => rfl, ?_, ?_, ?_⟩, ⟨?_, nofun, ?_⟩⟩
  · rintro _ (_ | _) <;> simp
  · rintro _ (_ | _) <;> simp
  · rintro _ (_ | _) (_ | _) _ _ <;> simp [delay]
  · exact fun _ => Function.injective_of_subsingleton _
  · exact fun s₁ s₂ x _ => by simp [Subsingleton.elim s₁ s₂]

/-- An earlier horizon is too early. -/
private example : ¬ delay.IsDynamicallyConsistent 0 := by
  rintro ⟨σ, hv, -⟩
  have h₁ : (σ.time nofun false : WithTop ℤ) ≤ σ.time nofun true + ((-1 : ℤ) : WithTop ℤ) :=
    hv.meets nofun true false nofun nofun
  have h₂ : σ.time nofun false = 0 := hv.zero _
  have h₃ := hv.le nofun true
  have h₄ : σ.time nofun false ≤ σ.time nofun true + -1 := by exact_mod_cast h₁
  lia

end Cslib.Algorithms.TemporalNetworks.CSTN
