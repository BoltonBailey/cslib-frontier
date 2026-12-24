/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze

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
  later. `Conditional.StrictHorizon` is about that definition. Here an observation can be used at
  the same time, as in [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler].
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

variable {V P G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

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
    squeeze_le_squeeze hM (hT s x) h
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
  · exact squeeze_le_nsmul hM (hT s x) Finset.card_image_le
  · exact squeeze_le_add hM (hT s x) (hT s y) (hw x y l) (hv.meets s x y l hl)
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
