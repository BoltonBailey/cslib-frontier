/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Game
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
import CslibFrontier.Foundations.Data.Finset.Rank
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Strategies of conditional networks with bounded natural numbers as times

If a conditional network with integer bounds has a strategy, it has one in which all times are
multiples of `1 / R` below a fixed horizon, where `R` is larger than the number of pairs of a
scenario and a time-point. In units of `1 / R` the times are natural numbers below `2 ^ L`, and this
is how they are written here: `ConditionalNetwork.MeetsScaled` has the bounds times `R`.

The horizon is that of `Conditional.StrictHorizon` and `Conditional.Horizon`. The rounding keeps the
integer part of every time, and replaces the fractional parts by their ranks.

## Main definitions

* `Cslib.Complexity.ConditionalNetwork.MeetsScaled`: natural numbers meet the constraints, in units
  of `1 / R`.
* `Cslib.Complexity.ConditionalNetwork.unconstrained`: the network with bounded natural numbers as
  times, without the constraints.

## Main results

* `Cslib.Complexity.ConditionalNetwork.isDynamicallyConsistentStrict_iff_scaled`: an observation can
  only be used later, and times are in an ordered field.
* `Cslib.Complexity.ConditionalNetwork.isDynamicallyConsistentStrict_int_iff`: the same for integer
  times, where `R` is `1`.
* `Cslib.Complexity.ConditionalNetwork.isDynamicallyConsistent_iff_scaled`: an observation can be
  used at the same time, and times are in any ordered commutative ring.

## References

* [M. Cairo and R. Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks Is
  PSPACE-complete*][CairoRizzi2016], Lemma 13
-/

public section

namespace Cslib.Complexity.ConditionalNetwork

open Algorithms.TemporalNetworks

/-! ### Rounding -/

section Round

variable {K : Type*} [LinearOrder K]

variable [CommRing K] [IsStrictOrderedRing K]

/-- Finitely many values with integer parts can be replaced by integers. -/
private theorem exists_round (S : Finset K) (hS : ∀ v ∈ S, ∃ a : ℤ, (a : K) ≤ v ∧ v < a + 1)
    {R : ℕ} (hR : S.card ≤ R) : ∃ φ : K → ℤ, ∀ v ∈ S, ∀ w ∈ S, ∀ δ : ℤ,
      v ≤ w + δ ↔ φ v ≤ φ w + δ * R := by
  classical
  choose! a ha ha' using hS
  -- the fractional parts
  let C := S.image fun v => v - a v
  have hC : (C.card : ℤ) ≤ R := by exact_mod_cast Finset.card_image_le.trans hR
  refine ⟨fun v => a v * R + C.orderedRank (v - a v), fun v hv w hw δ => ?_⟩
  have hcv : v - a v ∈ C := Finset.mem_image_of_mem _ hv
  have hcw : w - a w ∈ C := Finset.mem_image_of_mem _ hw
  have hlt {c : K} (hc : c ∈ C) : (C.orderedRank c : ℤ) < C.card := by
    exact_mod_cast Finset.mem_range.mp (C.image_orderedRank ▸ Finset.mem_image_of_mem _ hc)
  have h1 := hlt hcv
  have h2 := hlt hcw
  have h5 := ha v hv
  have h6 := ha' v hv
  have h7 := ha w hw
  have h8 := ha' w hw
  rcases lt_trichotomy (a v) (a w + δ) with h | h | h
  · have hk : (a v : K) + 1 ≤ a w + δ := by exact_mod_cast h
    exact iff_of_true (by linarith) (by nlinarith)
  · have hk : (a v : K) = a w + δ := by exact_mod_cast h
    rw [show a v * R + C.orderedRank (v - a v) ≤ a w * R + C.orderedRank (w - a w) + δ * R ↔
      (C.orderedRank (v - a v) : ℤ) ≤ C.orderedRank (w - a w) by
        rw [h]; constructor <;> intro <;> linarith, Nat.cast_le,
      C.orderedRank_strictMonoOn.le_iff_le hcv hcw]
    constructor <;> intro <;> linarith
  · have hk : (a w : K) + δ + 1 ≤ a v := by exact_mod_cast h
    exact iff_of_false (by linarith) (by nlinarith)

/-- Bounded values have integer parts, also if the order is not archimedean. -/
private theorem exists_floor {v : K} (h0 : 0 ≤ v) {H : ℕ} (hH : v ≤ H) :
    ∃ a : ℤ, (a : K) ≤ v ∧ v < a + 1 := by
  induction H with
  | zero => exact ⟨0, by simpa using h0, by simp at hH ⊢; linarith⟩
  | succ H ih =>
    rcases le_total v H with h | h
    · exact ih h
    · rcases hH.lt_or_eq with h' | h'
      · exact ⟨H, by exact_mod_cast h, by exact_mod_cast h'⟩
      · exact ⟨H + 1, by simp [h'], by simp [h']⟩

/-- `f` replaces the values in `S` by natural numbers in units of `1 / R`. -/
private structure IsRounding (S : Finset K) (B R : ℕ) (f : K → ℕ) : Prop where
  zero : f 0 = 0
  le : ∀ v ∈ S, f v ≤ B * R
  le_iff : ∀ v ∈ S, ∀ w ∈ S, ∀ δ : ℤ, v ≤ w + δ ↔ (f v : ℤ) ≤ f w + δ * R

omit [IsStrictOrderedRing K] in
private theorem IsRounding.lt_iff {S : Finset K} {B R : ℕ} {f : K → ℕ} (h : IsRounding S B R f)
    {v w : K} (hv : v ∈ S) (hw : w ∈ S) : f v < f w ↔ v < w := by
  have := h.le_iff w hw v hv 0
  simp only [Int.cast_zero, add_zero, zero_mul, Nat.cast_le] at this
  rw [← not_le, ← not_le, this]

private theorem exists_isRounding (S : Finset K) {B R : ℕ} (hS : ∀ v ∈ S, 0 ≤ v ∧ v ≤ B)
    (hR : S.card < R) : ∃ f, IsRounding S B R f := by
  classical
  have hS' : ∀ v ∈ insert 0 S, 0 ≤ v ∧ v ≤ B := by simpa using hS
  obtain ⟨φ, hφ⟩ := exists_round (insert 0 S) (fun v hv => exists_floor (hS' v hv).1 (hS' v hv).2)
    ((Finset.card_insert_le _ _).trans hR)
  have h0 : (0 : K) ∈ insert 0 S := Finset.mem_insert_self _ _
  have hge : ∀ v ∈ insert 0 S, φ 0 ≤ φ v := fun v hv => by
    simpa using (hφ 0 h0 v hv 0).mp (by simpa using (hS' v hv).1)
  refine ⟨fun v => (φ v - φ 0).toNat, by simp, fun v hv => ?_, fun v hv w hw δ => ?_⟩
  · have := (hφ v (Finset.mem_insert_of_mem hv) 0 h0 B).mp (by simpa using (hS v hv).2)
    rw [Int.toNat_le]
    push_cast at this ⊢
    linarith
  · have hv := Finset.mem_insert_of_mem (b := (0 : K)) hv
    have hw := Finset.mem_insert_of_mem (b := (0 : K)) hw
    rw [hφ v hv w hw δ, Int.toNat_of_nonneg (sub_nonneg.mpr (hge v hv)),
      Int.toNat_of_nonneg (sub_nonneg.mpr (hge w hw))]
    constructor <;> intro <;> linarith

private theorem isRounding_toNat (S : Finset ℤ) {B : ℕ} (hS : ∀ v ∈ S, 0 ≤ v ∧ v ≤ B) :
    IsRounding S B 1 Int.toNat where
  zero := rfl
  le v hv := by have := hS v hv; omega
  le_iff v hv w hw δ := by
    have := hS v hv
    have := hS w hw
    simp only [Int.cast_id, Nat.cast_one, mul_one]
    omega

end Round

/-! ### Strategies -/

/-- Natural numbers meet the constraints that have to hold in the scenario `s`, in units of
`1 / R`. -/
@[expose] def MeetsScaled (N : ConditionalNetwork) (R : ℕ) (s : Fin N.observations.length → Bool)
    (t : N.Point → ℕ) : Prop :=
  ∀ c ∈ N.constraints, ∀ x y : N.Point, x.val = c.source → y.val = c.target →
    (∀ p b, (p.val, b) ∈ c.label → s p = b) → (t y : ℤ) ≤ t x + c.bound * R

/-- The time-points and observations of a network, with natural numbers below `H` as times. The
constraints are left out, since they do not matter for whether a strategy is dynamic. -/
@[expose] def unconstrained (N : ConditionalNetwork) (H : ℕ) :
    CSTN N.Point (Fin N.observations.length) (Fin H) where
  zero := ⟨N.zero, List.mem_cons_self⟩
  obs := N.obs
  con _ _ _ := ⊤

variable {N : ConditionalNetwork} {L R M : ℕ}

section Ring

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isViable_iff {σ : (Fin N.observations.length → Bool) → N.Point → K} :
    (N.toLabeledCSTN K).IsViable σ ↔ ∀ s, ∀ c ∈ N.constraints, ∀ x y : N.Point, x.val = c.source →
      y.val = c.target → (∀ p b, (p.val, b) ∈ c.label → s p = b) → σ s y ≤ σ s x + c.bound :=
  forall_congr' fun s => ⟨fun h => meets_iff.mp fun x y l hl =>
      h x y l hl (isExecuted s x) (isExecuted s y),
    fun h x y l hl _ _ => meets_iff.mpr h x y l hl⟩

private theorem neg_le_con (hM : ∀ c ∈ N.constraints, -(M : ℤ) ≤ c.bound) (x y : N.Point) (l) :
    ((-(M : K) : K) : WithTop K) ≤ N.con K x y l := by
  cases hm : N.con K x y l with
  | top => exact le_top
  | coe w =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.minimum_mem hm)
    have : ((-(M : ℤ) : ℤ) : K) ≤ c.bound := Int.cast_le.mpr (hM c (List.mem_filter.mp hc).1)
    exact WithTop.coe_le_coe.mpr (by simpa using this)

/-- The times of a strategy. -/
private def times (σ : (Fin N.observations.length → Bool) → N.Point → K) : Finset K :=
  Finset.univ.image fun q : (Fin N.observations.length → Bool) × N.Point => σ q.1 q.2

omit [CommRing K] [IsStrictOrderedRing K] in
private theorem mem_times (σ : (Fin N.observations.length → Bool) → N.Point → K) (s) (x) :
    σ s x ∈ times σ := Finset.mem_image.mpr ⟨(s, x), Finset.mem_univ _, rfl⟩

omit [IsStrictOrderedRing K] in
private theorem times_bounded {σ : (Fin N.observations.length → Bool) → N.Point → K} {B : ℕ}
    (h : ∀ s x, 0 ≤ σ s x ∧ σ s x ≤ B) : ∀ v ∈ times σ, 0 ≤ v ∧ v ≤ B := by
  intro v hv
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
  exact h q.1 q.2

omit [CommRing K] [IsStrictOrderedRing K] in
private theorem card_times_lt {σ : (Fin N.observations.length → Bool) → N.Point → K}
    (hR : Fintype.card ((Fin N.observations.length → Bool) × N.Point) < R) :
    (times σ).card < R := Finset.card_image_le.trans_lt (by simpa using hR)

/-- The part of `isDynamicallyConsistentStrict_iff_scaled` that also holds for integers. -/
private theorem strict_iff_of_rounding (hM : ∀ c ∈ N.constraints, -(M : ℤ) ≤ c.bound)
    (hL : (Nat.card N.Point - 1) * M * R < 2 ^ L)
    (hround : ∀ σ : (Fin N.observations.length → Bool) → N.Point → K, ∀ B : ℕ,
      (∀ s x, 0 ≤ σ s x ∧ σ s x ≤ B) → ∃ f, IsRounding (times σ) B R f)
    (ψ : ℤ → K) (hψ : StrictMono ψ) (hψ' : ∀ a b δ : ℤ, a ≤ b + δ * R → ψ a ≤ ψ b + δ) :
    (N.toLabeledCSTN K).IsDynamicallyConsistent ↔
      ∃ σ : (Fin N.observations.length → Bool) → N.Point → Fin (2 ^ L),
        (∀ s, N.MeetsScaled R s fun x => (σ s x).val) ∧ OnlyUsesPast N.obs σ := by
  constructor
  · intro hc
    obtain ⟨σ, hv, hd, hb⟩ := (LabeledCSTN.isDynamicallyConsistentWithin_iff
      (fun _ x p h => absurd rfl h) (Nat.cast_nonneg M) (neg_le_con hM) le_rfl).mpr hc
    obtain ⟨f, hf⟩ := hround σ ((Nat.card N.Point - 1) * M) fun s x => by
      simpa using hb s x (isExecuted s x)
    rw [LabeledCSTN.isDynamic_iff_onlyUsesPast isExecuted] at hd
    refine ⟨fun s x => ⟨f (σ s x), (hf.le _ (mem_times σ s x)).trans_lt hL⟩,
      fun s c hc x y hx hy hs => (hf.le_iff _ (mem_times σ s y) _ (mem_times σ s x) _).mp
        (isViable_iff.mp hv s c hc x y hx hy hs), fun s s' x hs => Fin.ext ?_⟩
    exact congrArg f (hd s s' x fun p hp =>
      hs p ((hf.lt_iff (mem_times σ s _) (mem_times σ s x)).mpr hp))
  · rintro ⟨σ, hv, hd⟩
    refine ⟨fun s x => ψ (σ s x).val, isViable_iff.mpr fun s c hc x y hx hy hs =>
      hψ' _ _ _ (hv s c hc x y hx hy hs),
      (LabeledCSTN.isDynamic_iff_onlyUsesPast isExecuted).mpr fun s s' x hs => ?_⟩
    exact congrArg (fun a : Fin (2 ^ L) => ψ a.val) <| hd s s' x fun p hp =>
      hs p (hψ (Int.ofNat_lt.mpr hp))

/-- **Bounded natural numbers are enough**, if an observation can be used at the same time. -/
theorem isDynamicallyConsistent_iff_scaled (hN : N.observations.Nodup)
    (hM : ∀ c ∈ N.constraints, -(M : ℤ) ≤ c.bound)
    (hR : Fintype.card ((Fin N.observations.length → Bool) × N.Point) < R)
    (hL : (Nat.card N.Point - 1) * M * R < 2 ^ L) :
    (∃ h, (N.toCSTN K).IsDynamicallyConsistent h) ↔
      ∃ σ : CSTN.Strategy N.Point (Fin N.observations.length) (Fin (2 ^ L)),
        (∀ s, (N.MeetsScaled R s fun x => (σ.time s x).val) ∧
          (σ.time s ⟨N.zero, List.mem_cons_self⟩).val = 0) ∧
        (N.unconstrained (2 ^ L)).IsDynamic σ := by
  have hR0 : (0 : ℤ) < R := by exact_mod_cast (Nat.zero_le _).trans_lt hR
  constructor
  · intro hc
    obtain ⟨σ, hv, hd⟩ := (CSTN.isDynamicallyConsistent_iff_exists (N := N.toCSTN K)
      (obs_injective hN) (Nat.cast_nonneg M) (neg_le_con hM) le_rfl).mpr hc
    obtain ⟨f, hf⟩ := exists_isRounding (times σ.time) (B := (Nat.card N.Point - 1) * M)
      (times_bounded fun s x => ⟨hv.nonneg s x, by simpa using hv.le s x⟩) (card_times_lt hR)
    have hS := mem_times σ.time
    let τ : CSTN.Strategy N.Point (Fin N.observations.length) (Fin (2 ^ L)) :=
      ⟨fun s x => ⟨f (σ.time s x), (hf.le _ (hS s x)).trans_lt hL⟩, σ.order⟩
    refine ⟨τ, fun s => ⟨fun c hc x y hx hy hs => (hf.le_iff _ (hS s y) _ (hS s x) _).mp
        (meets_iff.mp (hv.meets s) c hc x y hx hy hs), ?_⟩,
      CSTN.IsDynamic.of_monotone (N₁ := N.toCSTN K) (N₂ := N.unconstrained (2 ^ L)) (σ := σ)
        (τ := τ) (obs_injective hN) rfl rfl (fun s x s' y h => ?_) hd⟩
    · exact (congrArg f (hv.zero s)).trans hf.zero
    · exact Fin.le_def.mpr (not_lt.mp fun hlt => h.not_gt ((hf.lt_iff (hS s' y) (hS s x)).mp hlt))
  · rintro ⟨σ, hv, hd⟩
    -- round down to integers
    let ψ (a : Fin (2 ^ L)) : K := (((a.val : ℤ) / R : ℤ) : K)
    have hψ : Monotone ψ := fun a b h => Int.cast_le.mpr
      (Int.ediv_le_ediv hR0 (Int.ofNat_le.mpr h))
    let τ : CSTN.Strategy N.Point (Fin N.observations.length) K :=
      ⟨fun s x => ψ (σ.time s x), σ.order⟩
    refine ⟨((2 ^ L : ℕ) : K), τ, ⟨fun s => ?_, fun s x => ?_, fun s x => ?_,
        fun s => meets_iff.mpr fun c hc x y hx hy hs => ?_⟩,
      CSTN.IsDynamic.of_monotone (N₁ := N.unconstrained (2 ^ L)) (N₂ := N.toCSTN K) (σ := σ)
        (τ := τ) (obs_injective hN) rfl rfl (fun s x s' y h => hψ h) hd⟩
    · change (((σ.time s ⟨N.zero, List.mem_cons_self⟩).val / R : ℤ) : K) = 0
      rw [(hv s).2]; simp
    · exact Int.cast_nonneg (Int.ediv_nonneg (Int.natCast_nonneg _) hR0.le)
    · have h1 : ((σ.time s x).val : ℤ) / R ≤ (2 ^ L : ℕ) :=
        (Int.ediv_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr (σ.time s x).isLt.le)
      exact (Int.cast_le.mpr h1).trans_eq (Int.cast_natCast _)
    · have := Int.ediv_le_ediv hR0 ((hv s).1 c hc x y hx hy hs)
      rw [Int.add_mul_ediv_right _ _ hR0.ne'] at this
      exact (Int.cast_le.mpr this).trans_eq (Int.cast_add _ _)

end Ring

/-- **Bounded natural numbers are enough**, if an observation can only be used later and times are
in an ordered field. This is false for integer times, where `R` has to be `1`. -/
theorem isDynamicallyConsistentStrict_iff_scaled {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hM : ∀ c ∈ N.constraints, -(M : ℤ) ≤ c.bound)
    (hR : Fintype.card ((Fin N.observations.length → Bool) × N.Point) < R)
    (hL : (Nat.card N.Point - 1) * M * R < 2 ^ L) :
    (N.toLabeledCSTN K).IsDynamicallyConsistent ↔
      ∃ σ : (Fin N.observations.length → Bool) → N.Point → Fin (2 ^ L),
        (∀ s, N.MeetsScaled R s fun x => (σ s x).val) ∧ OnlyUsesPast N.obs σ := by
  have hR0 : (0 : K) < R := by exact_mod_cast (Nat.zero_le _).trans_lt hR
  refine strict_iff_of_rounding hM hL
    (fun σ B hB => exists_isRounding _ (times_bounded hB) (card_times_lt hR)) (fun a => (a : K) / R)
    (fun a b h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hR0) fun a b δ h => ?_
  rw [div_le_iff₀ hR0, add_mul, div_mul_cancel₀ _ hR0.ne']
  exact_mod_cast h

/-- **Bounded natural numbers are enough**, if an observation can only be used later and times are
integers. -/
theorem isDynamicallyConsistentStrict_int_iff (hM : ∀ c ∈ N.constraints, -(M : ℤ) ≤ c.bound)
    (hL : (Nat.card N.Point - 1) * M < 2 ^ L) :
    (N.toLabeledCSTN ℤ).IsDynamicallyConsistent ↔
      ∃ σ : (Fin N.observations.length → Bool) → N.Point → Fin (2 ^ L),
        (∀ s, N.MeetsScaled 1 s fun x => (σ s x).val) ∧ OnlyUsesPast N.obs σ :=
  strict_iff_of_rounding hM (by simpa using hL)
    (fun _ _ hB => ⟨_, isRounding_toNat _ (times_bounded hB)⟩) id strictMono_id
    fun a b δ h => by simpa using h

end Cslib.Complexity.ConditionalNetwork
