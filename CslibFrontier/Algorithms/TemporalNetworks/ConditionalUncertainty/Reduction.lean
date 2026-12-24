/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Abel

/-!
# Uncertain durations as observations

A conditional network with uncertain durations (`CSTNU`) can be turned into one without
(`CSTNU.toConditional`). A contingent link gets a new observation, made when its least duration has
passed. If the result is `true`, the link ends then, and otherwise after its greatest duration. The
new network has a viable dynamic strategy exactly when the old one has
(`CSTNU.toConditional_iff`), with the same horizon. This gives a
checker, `CSTNU.isControllable` in `ConditionalUncertainty.Checker`.

The time by which a strategy has to end makes no difference if it is long enough
(`CSTNU.isDynamicallyControllable_iff_exists`).

## Proof

First, it is enough to control the least and the greatest durations
(`CSTNU.isDynamicallyControllableOn_extremes_iff`). Suppose a strategy handles these two values, `a`
and `b`, for one link, and let its duration be `d` in between. Execute every time-point at the
earlier of two times: the one in the run with `b`, and `d - a` after the one in the run with `a`.
This meets the constraints, because schedules are closed under shifts and minima. It is dynamic. As
long as the link has not ended, the two runs are the same, and the first time is the earlier one.
Once it has ended, `d` is known, and a run has not seen more than the new strategy has. This step is
done for one link after the other.

Things that happen at the same time are compared by their place: ends of links come first, then
observations in their order, and then everything else. So the strategies are treated as assignments
of keys, which are pairs of a time and a place, in lexicographic order.

For the least and the greatest durations, the two networks have the same strategies. The new
observation is known when the link ends at the latest. If it says that the link ends at once, the
end is seen at the same time.

For the horizon, every gap between consecutive times of a run that is longer than `M` is shortened
to `M`, as in `Conditional.Horizon`. No link takes longer than `M`, so the durations stay the same.

## Relation to the source

The conversion is that of Section 5 (Algorithm 1) of
[HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete]. It differs as follows.

* The source states that the conversion preserves dynamic controllability, without a proof. For the
  restriction to the least and the greatest durations it refers to
  [CairoRizzi2017][CairoRizzi2017]. Their result (Corollary 14) is about networks without
  observations, and strategies that react to the end of a link only at a later time. The proof here
  is not from the source.
* Definitions differ as described in `ConditionalUncertainty.Basic`.
* Algorithm 2 of the source uses the horizon `M * n`, for the number `n` of time-points and the
  largest absolute value `M` of a negative edge, without a proof that this is enough for networks
  with uncertain durations. Algorithm 1 uses the same formula for the converted network, and refers
  to a result for rational bounds. Here `(n - 1) • M` is shown to be enough for the network itself,
  if `M` is also at least every greatest duration.
* Algorithm 2 of the source, which works on the network itself, is in
  `ConditionalUncertainty.PropagationChecker`. Running times are not covered.

For networks without observations and without a horizon, that only the least and the greatest
durations matter is `STNU.isDynamicallyControllableOn_extremes_iff`. The proof there goes through
the edge-generation rules, which are not available for `CSTNU`.

The least durations are positive, as in the source. Without observations and without a horizon, the
theorem on the least and the greatest durations fails for links that can take no time: see the
example `overlap` in `Uncertainty.BackPropagation`.

## Main results

* `CSTNU.isDynamicallyControllableOn_extremes_iff`: only the least and the greatest durations
  matter.
* `CSTNU.toConditional_iff`: the conversion preserves dynamic controllability.
* `CSTNU.isDynamicallyControllable_iff_exists`: a horizon that is long enough.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

namespace CSTNU

variable {V P K G : Type*}

/-- Keys of the events in every drama: time, then place within the instant. A time-point that is
not the end of a link has the same key in two dramas that agree on everything with a smaller key. -/
private structure Causal [LinearOrder G] [Add G] (N : CSTNU V P K G) (Ω : Set (K → G))
    (κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞) : Prop where
  follows : ∀ s, ∀ ω ∈ Ω, ∀ k, κ s ω (N.tgt k) = toLex ((ofLex (κ s ω (N.act k))).1 + ω k, 0)
  causal : ∀ s s', ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x, ¬ N.links.IsContingent x →
    (∀ v, κ s ω v < κ s ω x ∨ κ s' ω' v < κ s ω x → κ s' ω' v = κ s ω v) →
    (∀ p, κ s ω (N.obs p) < κ s ω x → s p = s' p) →
    (∀ k, κ s ω (N.tgt k) < κ s ω x → ω k = ω' k) →
    κ s' ω' x = κ s ω x

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {N : CSTNU V P K G} {Ω : Set (K → G)} {κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞}

private theorem Causal.act_lt (h : N.Causal Ω κ) {s : P → Bool} {ω : K → G} (hω : ω ∈ Ω) {k : K}
    (hk : 0 < ω k) : κ s ω (N.act k) < κ s ω (N.tgt k) := by
  rw [h.follows s ω hω k]
  exact Prod.Lex.lt_iff.mpr (.inl (lt_add_of_pos_right _ hk))

/-- Two dramas with the same information below `b` have the same events below `b`. -/
private theorem Causal.agree [Finite V] (h : N.Causal Ω κ) (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k)
    {s s' : P → Bool} {ω ω' : K → G} (hω : ω ∈ Ω) (hω' : ω' ∈ Ω) {b : G ×ₗ ℕ∞}
    (hp : ∀ p, κ s ω (N.obs p) < b → κ s' ω' (N.obs p) < b → s p = s' p)
    (hk : ∀ k, κ s ω (N.tgt k) < b ∨ κ s' ω' (N.tgt k) < b → ω k = ω' k)
    {x : V} (hx : κ s ω x < b ∨ κ s' ω' x < b) : κ s' ω' x = κ s ω x := by
  by_contra hne
  let m : V → G ×ₗ ℕ∞ := fun x => min (κ s ω x) (κ s' ω' x)
  obtain ⟨y, ⟨hy, hyb⟩, hmin⟩ :=
    (Set.toFinite {y | κ s' ω' y ≠ κ s ω y ∧ m y < b}).exists_minimalFor m _
      ⟨x, hne, min_lt_iff.mpr hx⟩
  -- Below the least difference the two dramas agree.
  have below : ∀ z, m z < m y → κ s' ω' z = κ s ω z := fun z hz => by
    by_contra hz'
    exact absurd (hmin ⟨hz', hz.trans hyb⟩ hz.le) (not_le.mpr hz)
  have iffs : ∀ z, κ s ω z < m y ↔ κ s' ω' z < m y := fun z =>
    ⟨fun hz => below z (min_lt_of_left_lt hz) ▸ hz,
      fun hz => below z (min_lt_of_right_lt hz) ▸ hz⟩
  have hps : ∀ p, κ s ω (N.obs p) < m y → s p = s' p := fun p hz =>
    hp p (hz.trans hyb) (((iffs _).mp hz).trans hyb)
  have hks : ∀ k, κ s ω (N.tgt k) < m y → ω k = ω' k := fun k hz => hk k (.inl (hz.trans hyb))
  by_cases hc : N.links.IsContingent y
  · obtain ⟨k, rfl⟩ := hc
    have hωk : ω k = ω' k := hk k (min_lt_iff.mp hyb)
    have ha : κ s' ω' (N.act k) = κ s ω (N.act k) := below _ <| by
      rcases min_choice (κ s ω (N.tgt k)) (κ s' ω' (N.tgt k)) with e | e
      · exact (min_le_left _ _).trans_lt ((h.act_lt hω (hpos ω hω k)).trans_eq e.symm)
      · exact (min_le_right _ _).trans_lt ((h.act_lt hω' (hpos ω' hω' k)).trans_eq e.symm)
    exact hy (by rw [h.follows s' ω' hω', h.follows s ω hω, ha, hωk])
  · rcases min_choice (κ s ω y) (κ s' ω' y) with e | e
    · exact hy (h.causal s s' ω hω ω' hω' y hc
        (fun z hz => below z ((min_lt_iff.mpr hz).trans_eq e.symm))
        (fun p hz => hps p (hz.trans_eq e.symm)) fun k hz => hks k (hz.trans_eq e.symm))
    · refine hy (h.causal s' s ω' hω' ω hω y hc
        (fun z hz => (below z ((min_lt_iff.mpr hz.symm).trans_eq e.symm)).symm)
        (fun p hz => (hps p ((iffs _).mpr (hz.trans_eq e.symm))).symm)
        fun k hz => (hks k ((iffs _).mpr (hz.trans_eq e.symm))).symm).symm

/-- The same as `agree` at the key of an executable time-point. -/
private theorem Causal.agree_at [Finite V] (h : N.Causal Ω κ) (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k)
    {s s' : P → Bool} {ω ω' : K → G} (hω : ω ∈ Ω) (hω' : ω' ∈ Ω) {x : V}
    (hx : ¬ N.links.IsContingent x)
    (hp : ∀ p, κ s ω (N.obs p) < κ s ω x → κ s' ω' (N.obs p) < κ s ω x → s p = s' p)
    (hk : ∀ k, κ s ω (N.tgt k) < κ s ω x ∨ κ s' ω' (N.tgt k) < κ s ω x → ω k = ω' k) :
    κ s' ω' x = κ s ω x := by
  have ag : ∀ z, κ s ω z < κ s ω x ∨ κ s' ω' z < κ s ω x → κ s' ω' z = κ s ω z :=
    fun z hz => h.agree hpos hω hω' hp hk hz
  exact h.causal s s' ω hω ω' hω' x hx ag
    (fun p hz => hp p hz ((ag _ (.inl hz)).trans_lt hz)) fun k hz => hk k (.inl hz)

/-- Move a key later by `d`. -/
private def shift (d : G) (u : G ×ₗ ℕ∞) : G ×ₗ ℕ∞ := toLex ((ofLex u).1 + d, (ofLex u).2)

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem shift_shift (d e : G) (u : G ×ₗ ℕ∞) : shift d (shift e u) = shift (e + d) u := by
  simp [shift, add_assoc]

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem shift_zero (u : G ×ₗ ℕ∞) : shift 0 u = u := by simp [shift]

private theorem shift_lt {d : G} {u v : G ×ₗ ℕ∞} : shift d u < shift d v ↔ u < v := by
  simp [shift, Prod.Lex.lt_iff]

private theorem shift_le {d : G} {u v : G ×ₗ ℕ∞} : shift d u ≤ shift d v ↔ u ≤ v := by
  rw [← not_lt, ← not_lt, shift_lt]

private theorem shift_lt_iff {d : G} {u v : G ×ₗ ℕ∞} : shift d u < v ↔ u < shift (-d) v := by
  rw [← shift_lt (d := d) (v := shift (-d) v), shift_shift, neg_add_cancel, shift_zero]

private theorem le_shift {d : G} (hd : 0 ≤ d) (u : G ×ₗ ℕ∞) : u ≤ shift d u := by
  rw [Prod.Lex.le_iff]
  rcases hd.lt_or_eq with h | rfl
  · exact .inl (lt_add_of_pos_right _ h)
  · exact .inr (by simp [shift])

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem fst_min (u v : G ×ₗ ℕ∞) :
    (ofLex (min u v)).1 = min (ofLex u).1 (ofLex v).1 :=
  Prod.Lex.monotone_fst_ofLex.map_min

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The earlier of two keys at the first place. -/
private theorem min_toLex_zero (a b : G) :
    min (toLex (a, (0 : ℕ∞))) (toLex (b, 0)) = toLex (min a b, 0) := by
  have hm : Monotone fun c : G => toLex (c, (0 : ℕ∞)) := fun c d h => by
    rcases h.lt_or_eq with h | rfl
    · exact Prod.Lex.le_iff.mpr (.inl h)
    · exact le_rfl
  exact (hm.map_min).symm

section Interp
variable [DecidableEq K]

/-- The earlier of the run in which `k` takes `y`, and the run in which it takes `x`, moved
later. -/
private def interp (κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞) (k : K) (x y : G)
    (s : P → Bool) (ω : K → G) (v : V) : G ×ₗ ℕ∞ :=
  min (κ s (Function.update ω k y) v) (shift (ω k - x) (κ s (Function.update ω k x) v))

variable [Finite V] {k : K} {x y : G} {s : P → Bool} {ω : K → G}

/-- The run with the short duration sees the end of the link first. -/
private theorem Causal.tgt_le (h : N.Causal Ω κ) (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hxy : x ≤ y)
    (h₁ : Function.update ω k x ∈ Ω) (h₂ : Function.update ω k y ∈ Ω) :
    κ s (Function.update ω k x) (N.tgt k) ≤ κ s (Function.update ω k y) (N.tgt k) := by
  by_contra hlt
  rw [not_le] at hlt
  have ha := h.act_lt (s := s) h₂ (hpos _ h₂ k)
  have := h.agree hpos (s := s) (s' := s) h₁ h₂ (b := κ s (Function.update ω k y) (N.tgt k))
    (x := N.act k) (fun _ _ _ => rfl) (fun j hj => by
      by_cases hjk : j = k
      · subst hjk; exact absurd hj (by simp [hlt.le])
      · simp [hjk]) (.inr ha)
  rw [h.follows s _ h₁, h.follows s _ h₂, this] at hlt
  simp [Prod.Lex.lt_iff, hxy.not_gt] at hlt

/-- Until the link ends in the run with the short duration, both runs are the same. -/
private theorem Causal.same (h : N.Causal Ω κ) (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hxy : x ≤ y)
    (h₁ : Function.update ω k x ∈ Ω) (h₂ : Function.update ω k y ∈ Ω) {v : V}
    (hv : κ s (Function.update ω k x) v < κ s (Function.update ω k x) (N.tgt k) ∨
      ¬ N.links.IsContingent v ∧
        κ s (Function.update ω k x) v ≤ κ s (Function.update ω k x) (N.tgt k)) :
    κ s (Function.update ω k y) v = κ s (Function.update ω k x) v := by
  have key : ∀ b ≤ κ s (Function.update ω k x) (N.tgt k), ∀ j,
      κ s (Function.update ω k x) (N.tgt j) < b ∨ κ s (Function.update ω k y) (N.tgt j) < b →
      Function.update ω k x j = Function.update ω k y j := fun b hb j hj => by
    by_cases hjk : j = k
    · subst hjk
      exact absurd hj (by simp [hb, hb.trans (h.tgt_le hpos hxy h₁ h₂)])
    · simp [hjk]
  rcases hv with hv | ⟨hc, hv⟩
  · exact h.agree hpos h₁ h₂ (fun _ _ _ => rfl) (key _ le_rfl) (.inl hv)
  · exact h.agree_at hpos h₁ h₂ hc (fun _ _ _ => rfl) (key _ hv)

private theorem Causal.interp (h : N.Causal Ω κ) (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hxy : x ≤ y) :
    N.Causal {ω | x ≤ ω k ∧ ω k ≤ y ∧ Function.update ω k x ∈ Ω ∧ Function.update ω k y ∈ Ω}
      (interp κ k x y) where
  follows s ω := by
    rintro ⟨hx, hy, h₁, h₂⟩ j
    have hmin := fst_min (κ s (Function.update ω k y) (N.act j))
      (shift (ω k - x) (κ s (Function.update ω k x) (N.act j)))
    unfold CSTNU.interp
    rw [hmin, h.follows s _ h₁, h.follows s _ h₂]
    simp only [shift, ofLex_toLex, min_toLex_zero, ← min_add_add_right]
    by_cases hjk : j = k
    · subst hjk
      rw [h.same (s := s) hpos hxy h₁ h₂ (.inl (h.act_lt h₁ (hpos _ h₁ j)))]
      simp [add_assoc, hx, hy]
    · simp [hjk, add_right_comm]
  causal s s' ω := by
    rintro ⟨hx, hy, h₁, h₂⟩ ω' ⟨hx', hy', h₁', h₂'⟩ v hv hall hp₀ hk₀
    set b := CSTNU.interp κ k x y s ω v with hb
    have iffs : ∀ z, CSTNU.interp κ k x y s ω z < b ↔ CSTNU.interp κ k x y s' ω' z < b := fun z =>
      ⟨fun hz => (hall z (.inl hz)).trans_lt hz, fun hz => (hall z (.inr hz)) ▸ hz⟩
    have hp := fun p => And.intro (iffs (N.obs p)) (hp₀ p)
    have hk := fun k => And.intro (iffs (N.tgt k)) (hk₀ k)
    -- Both dramas agree on what the long runs see before `b`.
    have hi : ∀ {z}, κ s (Function.update ω k y) z < b → CSTNU.interp κ k x y s ω z < b :=
      fun hz => min_lt_of_left_lt hz
    have hi' : ∀ {z}, κ s' (Function.update ω' k y) z < b → CSTNU.interp κ k x y s' ω' z < b :=
      fun hz => min_lt_of_left_lt hz
    have lo : ∀ {z}, κ s (Function.update ω k x) z < shift (-(ω k - x)) b →
        CSTNU.interp κ k x y s ω z < b := fun hz => min_lt_of_right_lt (shift_lt_iff.mpr hz)
    have lo' : ∀ {z}, κ s' (Function.update ω' k x) z < shift (-(ω' k - x)) b →
        CSTNU.interp κ k x y s' ω' z < b := fun hz => min_lt_of_right_lt (shift_lt_iff.mpr hz)
    have upd : ∀ (c : G) j, (CSTNU.interp κ k x y s ω (N.tgt j) < b ∨
        CSTNU.interp κ k x y s' ω' (N.tgt j) < b) →
        Function.update ω k c j = Function.update ω' k c j := fun c j hj => by
      by_cases hjk : j = k
      · subst hjk; simp
      · simpa [hjk] using (hk j).2 (hj.elim id (hk j).1.mpr)
    have hiEq : κ s (Function.update ω k y) v = b → κ s' (Function.update ω' k y) v = b :=
      fun e => (h.agree_at hpos h₂ h₂' hv (fun p hq _ => (hp p).2 (hi (e ▸ hq)))
        (fun j hj => upd y j (by rw [e] at hj; exact hj.imp hi hi'))).trans e
    by_cases hend : CSTNU.interp κ k x y s ω (N.tgt k) < b
    · -- The link has ended, so its duration is known.
      have hd : ω k = ω' k := (hk k).2 hend
      rw [← hd] at lo'
      have hiLt : ¬ κ s' (Function.update ω' k y) v < b := fun hz => by
        have := h.agree hpos h₂ h₂' (fun p hq _ => (hp p).2 (hi hq))
          (fun j hj => upd y j (hj.imp hi hi')) (.inr hz)
        exact (hi (z := v) (this ▸ hz)).ne hb.symm
      have loLt : ¬ κ s' (Function.update ω' k x) v < shift (-(ω k - x)) b := fun hz => by
        have := h.agree hpos h₁ h₁' (fun p hq _ => (hp p).2 (lo hq))
          (fun j hj => upd x j (hj.imp lo lo')) (.inr hz)
        exact (lo (z := v) (this ▸ hz)).ne hb.symm
      have hge : b ≤ CSTNU.interp κ k x y s' ω' v := by
        refine le_min (not_lt.mp hiLt) (not_lt.mp fun hz => loLt ?_)
        rw [← hd] at hz
        exact shift_lt_iff.mp hz
      refine le_antisymm ?_ hge
      rcases min_choice (κ s (Function.update ω k y) v)
        (shift (ω k - x) (κ s (Function.update ω k x) v)) with e | e
      · exact (min_le_left _ _).trans (hiEq e.symm).le
      · have e' : κ s (Function.update ω k x) v = shift (-(ω k - x)) b := by
          rw [hb, CSTNU.interp, e, shift_shift, add_neg_cancel, shift_zero]
        have := h.agree_at hpos h₁ h₁' hv (fun p hq _ => (hp p).2 (lo (e' ▸ hq)))
          (fun j hj => upd x j (by rw [e'] at hj; exact hj.imp lo lo'))
        refine (min_le_right _ _).trans ?_
        rw [this, e', ← hd, shift_shift, neg_add_cancel, shift_zero]
    · -- The link has not ended, so both dramas follow their long runs.
      have hend' : ¬ CSTNU.interp κ k x y s' ω' (N.tgt k) < b := fun hz => hend ((hk k).1.mpr hz)
      have pend : ∀ {t : P → Bool} {η : K → G}, x ≤ η k → Function.update η k x ∈ Ω →
          Function.update η k y ∈ Ω → b ≤ CSTNU.interp κ k x y t η (N.tgt k) →
          shift (η k - x) (κ t (Function.update η k x) v) ≤ b →
          κ t (Function.update η k y) v ≤ shift (η k - x) (κ t (Function.update η k x) v) :=
        fun hη m₁ m₂ hn hz => by
          rw [h.same hpos hxy m₁ m₂
            (.inr ⟨hv, shift_le.mp ((hz.trans hn).trans (min_le_right _ _))⟩)]
          exact le_shift (sub_nonneg.mpr hη) _
      have e : κ s (Function.update ω k y) v = b := by
        rcases min_choice (κ s (Function.update ω k y) v)
          (shift (ω k - x) (κ s (Function.update ω k x) v)) with e | e
        · exact e.symm
        · refine le_antisymm ?_ (min_le_left _ _)
          have hz : shift (ω k - x) (κ s (Function.update ω k x) v) = b := e.symm
          exact hz ▸ pend hx h₁ h₂ (not_lt.mp hend) hz.le
      have e' := hiEq e
      refine le_antisymm ((min_le_left _ _).trans e'.le) (le_min e'.ge ?_)
      by_contra hz
      rw [not_le] at hz
      exact absurd (pend hx' h₁' h₂' (not_lt.mp hend') hz.le) (not_le.mpr (e' ▸ hz))

end Interp


/-! ### Strategies -/

omit [IsOrderedAddMonoid G] [AddCommGroup G] in
private theorem time_le {u v : G ×ₗ ℕ∞} (h : u < v) : (ofLex u).1 ≤ (ofLex v).1 :=
  Prod.Lex.monotone_fst _ _ h.le

/-- Keys whose times meet everything, with places that suit the kind of time-point. -/
private structure Good (N : CSTNU V P K G) (h : G) (Ω : Set (K → G))
    (κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞) : Prop extends N.Causal Ω κ where
  zero : ∀ s, ∀ ω ∈ Ω, (ofLex (κ s ω N.zero)).1 = 0
  nonneg : ∀ s, ∀ ω ∈ Ω, ∀ x, 0 ≤ (ofLex (κ s ω x)).1
  le : ∀ s, ∀ ω ∈ Ω, ∀ x, (ofLex (κ s ω x)).1 ≤ h
  meets : ∀ s, ∀ ω ∈ Ω, ∀ x y l, CSTN.Sat s l →
    ((ofLex (κ s ω y)).1 : WithTop G) ≤ (ofLex (κ s ω x)).1 + N.con x y l
  obs_lt : ∀ s, ∀ ω ∈ Ω, ∀ p, (ofLex (κ s ω (N.obs p))).2 < ⊤
  other : ∀ s, ∀ ω ∈ Ω, ∀ x, ¬ N.links.IsContingent x → (∀ p, N.obs p ≠ x) → (ofLex (κ s ω x)).2 = ⊤

section ToKey
open Classical in
/-- The keys of a strategy. -/
private noncomputable def key (N : CSTNU V P K G) (σ : (K → G) → CSTN.Strategy V P G) (s : P → Bool)
    (ω : K → G) (x : V) : G ×ₗ ℕ∞ :=
  toLex ((σ ω).time s x, if N.links.IsContingent x then 0 else N.pos (σ ω) s x + 1)

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem pos_other {M : CSTN V P G} {σ : CSTN.Strategy V P G} {s : P → Bool} {x : V}
    (hx : ∀ p, M.obs p ≠ x) : M.pos σ s x = ⊤ := by
  simp [CSTN.pos, hx]

omit [IsOrderedAddMonoid G] in
private theorem good_key {h : G} {σ : (K → G) → CSTN.Strategy V P G} (ho : Function.Injective N.obs)
    (hot : ∀ p k, N.obs p ≠ N.tgt k) (hv : N.IsViableOn h Ω σ) (hd : N.IsDynamicOn Ω σ) :
    N.Good h Ω (N.key σ) where
  follows s ω hω k := by
    simp [key, hv.follows ω hω, show N.links.IsContingent (N.tgt k) from ⟨k, rfl⟩]
  zero s ω hω := (hv.viable ω hω).zero s
  nonneg s ω hω := (hv.viable ω hω).nonneg s
  le s ω hω := (hv.viable ω hω).le s
  meets s ω hω := (hv.viable ω hω).meets s
  obs_lt s ω hω p := by
    have : ¬ N.links.IsContingent (N.obs p) := fun ⟨k, hk⟩ => hot p k hk.symm
    simp only [key, this, CSTN.pos_obs ho, ite_false, ofLex_toLex]
    exact_mod_cast ENat.natCast_lt_top ((σ ω).order s p + 1)
  other s ω hω x hx hx' := by simp [key, hx, pos_other hx']
  causal s s' ω hω ω' hω' x hx hall hp hk := by
    have hot' : ∀ p, ¬ N.links.IsContingent (N.obs p) := fun p ⟨k, hk⟩ => hot p k hk.symm
    have key_eq : ∀ (t : P → Bool) (η : K → G) p,
        N.key σ t η (N.obs p) = toLex ((σ η).time t (N.obs p), ((σ η).order t p : ℕ∞) + 1) :=
      fun t η p => by simp [key, hot', CSTN.pos_obs ho]
    have hkx : N.key σ s ω x = toLex ((σ ω).time s x, N.pos (σ ω) s x + 1) := by simp [key, hx]
    -- What is before `x` in the sense of the source is below its key.
    have toKey : ∀ (t : P → Bool) (η : K → G) p,
        N.Before (σ η) ((σ ω).time s x) (N.pos (σ ω) s x) t p →
        N.key σ t η (N.obs p) < N.key σ s ω x := by
      rintro t η p ⟨h₁, h₂⟩
      rw [key_eq, hkx, Prod.Lex.lt_iff]
      rcases h₁.lt_or_eq with e | e
      · exact .inl e
      · exact .inr ⟨e, (ENat.add_lt_add_iff_right (by simp)).mpr h₂⟩
    have ofKey : ∀ p, N.key σ s ω (N.obs p) < N.key σ s ω x →
        N.Before (σ ω) ((σ ω).time s x) (N.pos (σ ω) s x) s p := by
      intro p hlt
      refine ⟨by simpa [key] using time_le hlt, ?_⟩
      rw [key_eq, hkx, Prod.Lex.lt_iff] at hlt
      rcases hlt with e | ⟨-, e⟩
      · by_cases hq : ∃ q, N.obs q = x
        · obtain ⟨q, rfl⟩ := hq
          rw [CSTN.pos_obs ho]
          exact_mod_cast hd.coherent ω hω s p q e
        · rw [pos_other (by simpa using hq)]
          exact ENat.natCast_lt_top _
      · exact (ENat.add_lt_add_iff_right (by simp)).mp e
    have ofEq : ∀ p, N.key σ s' ω' (N.obs p) = N.key σ s ω (N.obs p) →
        (σ ω').time s' (N.obs p) = (σ ω).time s (N.obs p) ∧
          ((σ ω').order s' p : ℕ∞) = (σ ω).order s p := fun p e => by
      rw [key_eq, key_eq] at e
      have := Prod.ext_iff.mp (toLex.injective e)
      exact ⟨this.1, by simpa using this.2⟩
    have := hd.dynamic s s' ω hω ω' hω' x hx ?_ ?_
    · simp [key, hx, this.1, this.2]
    · ext ⟨p, b⟩
      constructor
      · rintro ⟨hb, hq⟩
        have hlt := toKey s ω p hq
        have e := ofEq p (hall _ (.inl hlt))
        exact ⟨hb.trans (hp p hlt), e.1.trans_le hq.1, e.2.trans_lt hq.2⟩
      · rintro ⟨hb, hq⟩
        have e' := hall _ (.inr (toKey s' ω' p hq))
        have hlt := e' ▸ toKey s' ω' p hq
        exact ⟨hb.trans (hp p hlt).symm, ofKey p hlt⟩
    · have tgt_lt : ∀ (t : P → Bool) (η : K → G) j, (σ η).time t (N.tgt j) ≤ (σ ω).time s x →
          N.key σ t η (N.tgt j) < N.key σ s ω x := fun t η j hj => by
        rw [hkx, key, ite_eq_left ⟨j, rfl⟩, Prod.Lex.lt_iff]
        rcases hj.lt_or_eq with e | e
        · exact .inl e
        · exact .inr ⟨e, by simp⟩
      ext ⟨j, d⟩
      simp only [STNU.history, Set.mem_ofPred_eq, STNU.Reaction.seen_instantaneous,
        hv.follows ω hω, hv.follows ω' hω',
        add_sub_cancel_left]
      rw [← hv.follows ω hω, ← hv.follows ω' hω']
      constructor
      · rintro ⟨h₁, h₂⟩
        have hlt := tgt_lt s ω j h₁
        have e := congrArg (fun u => (ofLex u).1) (hall _ (.inl hlt))
        exact ⟨e.trans_le h₁, (hk j hlt).symm.trans h₂⟩
      · rintro ⟨h₁, h₂⟩
        have hlt := tgt_lt s' ω' j h₁
        have e' := hall _ (.inr hlt)
        have e := congrArg (fun u => (ofLex u).1) e'
        exact ⟨e.symm.trans_le h₁, (hk j (e' ▸ hlt)).trans h₂⟩
end ToKey

section OfKey
/-- The rank of an observation. Ties are broken by `e`. -/
private noncomputable def rank [Fintype P] (N : CSTNU V P K G) (e : P → ℕ) (f : V → G ×ₗ ℕ∞)
    (p : P) : ℕ :=
  (Finset.univ.filter fun q => toLex (f (N.obs q), e q) < toLex (f (N.obs p), e p)).card

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem rank_lt [Fintype P] {e : P → ℕ} {f : V → G ×ₗ ℕ∞} {p q : P}
    (h : toLex (f (N.obs p), e p) < toLex (f (N.obs q), e q)) : N.rank e f p < N.rank e f q := by
  refine Finset.card_lt_card ⟨fun r hr => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.trans h
  · have := hs (show p ∈ _ by simpa using h)
    simp at this

/-- Good keys give a strategy. -/
private theorem Good.controllable [Finite V] {h : G} (hg : N.Good h Ω κ)
    (ho : Function.Injective N.obs) (hot : ∀ p k, N.obs p ≠ N.tgt k)
    (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) : N.IsDynamicallyControllableOn h Ω := by
  classical
  have : Finite P := Finite.of_injective _ ho
  have := Fintype.ofFinite P
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin P
  let e : P → ℕ := fun p => eqv p
  have he : Function.Injective e := Fin.val_injective.comp eqv.injective
  have hot' : ∀ p, ¬ N.links.IsContingent (N.obs p) := fun p ⟨k, hk⟩ => hot p k hk.symm
  have rlt : ∀ s ω p q, κ s ω (N.obs p) < κ s ω (N.obs q) →
      N.rank e (κ s ω) p < N.rank e (κ s ω) q := fun s ω p q hlt =>
    rank_lt (Prod.Lex.lt_iff.mpr (.inl hlt))
  refine ⟨fun ω => ⟨fun s x => (ofLex (κ s ω x)).1, fun s => N.rank e (κ s ω)⟩,
    ⟨fun ω hω => ⟨fun s => hg.zero s ω hω, fun s => hg.nonneg s ω hω, fun s => hg.le s ω hω,
      fun s => hg.meets s ω hω⟩, fun ω hω s k => by simp [hg.follows s ω hω]⟩,
    ⟨fun ω hω s p q hpq => ?_, fun ω hω s p q hpq => ?_, ?_⟩⟩
  · by_contra hne
    rcases lt_trichotomy (toLex (κ s ω (N.obs p), e p)) (toLex (κ s ω (N.obs q), e q)) with
      hl | hl | hl
    · exact (rank_lt hl).ne hpq
    · exact hne (he (Prod.ext_iff.mp (toLex.injective hl)).2)
    · exact (rank_lt hl).ne' hpq
  · exact rlt s ω p q (Prod.Lex.lt_iff.mpr (.inl hpq))
  intro s s' ω hω ω' hω' x hx hH hD
  dsimp only at hH hD ⊢
  have hp : ∀ p, κ s ω (N.obs p) < κ s ω x → s p = s' p := fun p hlt => by
    refine (Set.ext_iff.mp hH (p, s p)).mp ⟨rfl, time_le hlt, ?_⟩ |>.1
    by_cases hq : ∃ q, N.obs q = x
    · obtain ⟨q, rfl⟩ := hq
      rw [CSTN.pos_obs ho]
      exact_mod_cast rlt s ω p q hlt
    · rw [pos_other (by simpa using hq)]
      exact ENat.natCast_lt_top _
  have hk : ∀ k, κ s ω (N.tgt k) < κ s ω x ∨ κ s' ω' (N.tgt k) < κ s ω x → ω k = ω' k := by
    rintro k (hlt | hlt)
    · have := ((Set.ext_iff.mp hD (k, ω k)).mp ⟨time_le hlt, by simp [hg.follows s ω hω]⟩).2
      simpa [hg.follows s' ω' hω'] using this.symm
    · have := ((Set.ext_iff.mp hD (k, ω' k)).mpr ⟨time_le hlt, by simp [hg.follows s' ω' hω']⟩).2
      simpa [hg.follows s ω hω] using this
  have hxe := hg.toCausal.agree_at hpos hω hω' hx (fun p h₁ _ => hp p h₁) hk
  refine ⟨by rw [hxe], ?_⟩
  by_cases hq : ∃ q, N.obs q = x
  · obtain ⟨q, rfl⟩ := hq
    rw [CSTN.pos_obs ho, CSTN.pos_obs ho]
    refine congrArg Nat.cast ?_
    change N.rank e (κ s' ω') q = N.rank e (κ s ω) q
    -- The observations of lower rank are the same.
    unfold rank
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxe]
    have iffs : ∀ z, κ s ω z < κ s ω (N.obs q) ↔ κ s' ω' z < κ s ω (N.obs q) := fun z =>
      ⟨fun hz => (hg.toCausal.agree hpos hω hω' (fun p h₁ _ => hp p h₁) hk (.inl hz)).trans_lt hz,
       fun hz => (hg.toCausal.agree hpos hω hω' (fun p h₁ _ => hp p h₁) hk (.inr hz)) ▸ hz⟩
    have tie₁ : κ s ω (N.obs p) = κ s ω (N.obs q) → κ s' ω' (N.obs p) = κ s ω (N.obs q) :=
      fun h' => (hg.toCausal.agree_at hpos hω hω' (hot' p) (fun r h₁ _ => hp r (h' ▸ h₁))
        (fun k hh => hk k (h' ▸ hh))).trans h'
    have tie₂ : κ s' ω' (N.obs p) = κ s ω (N.obs q) → κ s ω (N.obs p) = κ s ω (N.obs q) :=
      fun h' => (hg.toCausal.agree_at hpos hω' hω (hot' p)
        (fun r h₁ h₂ => (hp r (h' ▸ h₂)).symm)
        (fun k hh => (hk k (h' ▸ hh.symm)).symm)).trans h'
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    exact or_congr (iffs _).symm (and_congr_left fun _ => ⟨tie₂, tie₁⟩)
  · rw [pos_other (by simpa using hq), pos_other (by simpa using hq)]
end OfKey


/-! ### A long enough horizon -/

section Horizon
variable [Fintype V]

open Classical in
/-- The keys after every gap between the times of a run is shortened to at most `M`. -/
private noncomputable def squeezeKey (M : G) (κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞)
    (s : P → Bool) (ω : K → G) (x : V) : G ×ₗ ℕ∞ :=
  toLex (CSTN.squeeze M (Finset.univ.image fun v => (ofLex (κ s ω v)).1) (ofLex (κ s ω x)).1,
    (ofLex (κ s ω x)).2)

/-- Shortening keeps the order within a run. -/
private theorem squeezeKey_lt {M : G} (hM : 0 < M) {s : P → Bool} {ω : K → G} {x y : V}
    (h : κ s ω x < κ s ω y) : squeezeKey M κ s ω x < squeezeKey M κ s ω y := by
  classical
  rw [Prod.Lex.lt_iff] at h ⊢
  rcases h with h | ⟨h, h'⟩
  · exact .inl (CSTN.squeeze_lt_squeeze hM (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h)
  · exact .inr ⟨congrArg (CSTN.squeeze M _) h, h'⟩

private theorem squeezeKey_lt_iff {M : G} (hM : 0 < M) {s : P → Bool} {ω : K → G} {x y : V} :
    squeezeKey M κ s ω x < squeezeKey M κ s ω y ↔ κ s ω x < κ s ω y := by
  refine ⟨fun h => ?_, squeezeKey_lt hM⟩
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with e | e
  · exact lt_asymm h (squeezeKey_lt hM e)
  · exact h.ne (by simp [squeezeKey, e])

/-- A distance of at most `M` is kept. -/
private theorem squeezeKey_add {M d : G} (hM : 0 ≤ M) (hd : 0 ≤ d) (hdM : d ≤ M) {s : P → Bool}
    {ω : K → G} {x y : V} (h : (ofLex (κ s ω y)).1 = (ofLex (κ s ω x)).1 + d) :
    (ofLex (squeezeKey M κ s ω y)).1 = (ofLex (squeezeKey M κ s ω x)).1 + d := by
  classical
  have mem : ∀ v, (ofLex (κ s ω v)).1 ∈ Finset.univ.image fun v => (ofLex (κ s ω v)).1 :=
    fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have h₁ := CSTN.squeeze_le_add hM (mem x) (mem y) (w := (d : WithTop G))
    (WithTop.coe_le_coe.mpr ((neg_nonpos.mpr hM).trans hd)) (by exact_mod_cast h.le)
  have h₂ := CSTN.squeeze_le_add hM (mem y) (mem x) (w := ((-d : G) : WithTop G))
    (WithTop.coe_le_coe.mpr (neg_le_neg hdM)) (by rw [h]; norm_cast; simp)
  norm_cast at h₁ h₂
  exact le_antisymm h₁ (le_add_neg_iff_add_le.mp h₂)

omit [IsOrderedAddMonoid G] in
/-- If two runs agree on `x` and on everything before it, they still agree on `x`. -/
private theorem squeezeKey_congr {M : G} {s s' : P → Bool} {ω ω' : K → G} {x : V}
    (hx : κ s' ω' x = κ s ω x)
    (h : ∀ v, κ s ω v < κ s ω x ∨ κ s' ω' v < κ s ω x → κ s' ω' v = κ s ω v) :
    squeezeKey M κ s' ω' x = squeezeKey M κ s ω x := by
  unfold squeezeKey
  rw [hx]
  refine congrArg (fun t => toLex (t, _)) (CSTN.squeeze_congr fun a ha => ?_)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [h v (.inr (Prod.Lex.lt_iff.mpr (.inl ha)))]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [h v (.inl (Prod.Lex.lt_iff.mpr (.inl ha)))]⟩

/-- Shortened keys are still causal. No link takes longer than `M`, so its duration is kept. -/
private theorem Causal.squeeze [Finite K] {M : G} (hM : 0 < M) (h : N.Causal Ω κ)
    (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hle : ∀ ω ∈ Ω, ∀ k, ω k ≤ M) :
    N.Causal Ω (squeezeKey M κ) where
  follows s ω hω k := by
    have e := squeezeKey_add (κ := κ) (s := s) (ω := ω) (x := N.act k) (y := N.tgt k) hM.le
      (hpos ω hω k).le (hle ω hω k) (by simp [h.follows s ω hω k])
    refine ofLex.injective (Prod.ext e ?_)
    simp [squeezeKey, h.follows s ω hω k]
  causal s s' ω hω ω' hω' x hx hall hp hk := by
    replace hp : ∀ p, κ s ω (N.obs p) < κ s ω x → s p = s' p := fun p hlt =>
      hp p (squeezeKey_lt hM hlt)
    replace hk : ∀ k, κ s ω (N.tgt k) < κ s ω x → ω k = ω' k := fun k hlt =>
      hk k (squeezeKey_lt hM hlt)
    -- A link that ends before `x` in the other run also does so in this one.
    have ends : ∀ k, κ s' ω' (N.tgt k) < κ s ω x → κ s ω (N.tgt k) < κ s ω x := by
      by_contra! hne
      obtain ⟨k, ⟨hk₁, hk₂⟩, hmin⟩ :=
        (Set.toFinite {k | κ s' ω' (N.tgt k) < κ s ω x ∧
          κ s ω x ≤ κ s ω (N.tgt k)}).exists_minimalFor (fun k => κ s' ω' (N.tgt k)) _ hne
      -- Before the first link for which this fails, the runs are the same.
      have ag : ∀ v, κ s ω v < κ s' ω' (N.tgt k) ∨ κ s' ω' v < κ s' ω' (N.tgt k) →
          κ s' ω' v = κ s ω v := fun v hv =>
        h.agree hpos hω hω' (fun p h₁ _ => hp p (h₁.trans hk₁)) (fun j hj => hk j <| by
          rcases hj with hj | hj
          · exact hj.trans hk₁
          · by_contra hj'
            exact absurd (hmin ⟨hj.trans hk₁, not_lt.mp hj'⟩ hj.le) (not_le.mpr hj)) hv
      have ha' := h.act_lt (s := s') hω' (hpos ω' hω' k)
      have ha : κ s' ω' (N.act k) = κ s ω (N.act k) := ag _ (.inr ha')
      have hsa : squeezeKey M κ s' ω' (N.act k) = squeezeKey M κ s ω (N.act k) :=
        squeezeKey_congr ha fun v hv => ag v (by
          rw [← ha] at hv
          exact hv.imp ha'.trans' ha'.trans')
      have hax := time_le (ha ▸ ha'.trans hk₁)
      have hxe := Prod.Lex.monotone_fst _ _ hk₂
      rw [h.follows s ω hω] at hxe
      -- Everything between the start of the link and `x` takes at most `M`.
      have ex := squeezeKey_add (κ := κ) (s := s) (ω := ω) (x := N.act k) (y := x) hM.le
        (sub_nonneg.mpr hax) (sub_le_iff_le_add'.mpr (hxe.trans (by simpa using hle ω hω k)))
        (add_sub_cancel _ _).symm
      have et := squeezeKey_add (κ := κ) (s := s') (ω := ω') (x := N.act k) (y := N.tgt k) hM.le
        (hpos ω' hω' k).le (hle ω' hω' k) (by simp [h.follows s' ω' hω' k])
      have hlt : squeezeKey M κ s' ω' (N.tgt k) < squeezeKey M κ s ω x := by
        have := hk₁
        rw [h.follows s' ω' hω', ha, Prod.Lex.lt_iff] at this
        rw [Prod.Lex.lt_iff, et, ex, hsa]
        rcases this with e | ⟨e, e'⟩
        · exact .inl (by simpa [lt_sub_iff_add_lt'] using e)
        · exact .inr ⟨by simp [← e], by simpa [squeezeKey, h.follows s' ω' hω'] using e'⟩
      exact absurd ((squeezeKey_lt_iff hM).mp (hall _ (.inr hlt) ▸ hlt)) (not_lt.mpr hk₂)
    have hk' : ∀ k, κ s ω (N.tgt k) < κ s ω x ∨ κ s' ω' (N.tgt k) < κ s ω x → ω k = ω' k :=
      fun k hlt => hk k (hlt.elim id (ends k))
    exact squeezeKey_congr (h.agree_at hpos hω hω' hx (fun p h₁ _ => hp p h₁) hk') fun v hv =>
      h.agree hpos hω hω' (fun p h₁ _ => hp p h₁) hk' hv

/-- Shortened keys still meet all constraints, and end early. -/
private theorem Good.squeeze [Finite K] {h M H : G} (hM : 0 < M) (hg : N.Good h Ω κ)
    (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hle : ∀ ω ∈ Ω, ∀ k, ω k ≤ M)
    (hc : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Fintype.card V - 1) • M ≤ H) :
    N.Good H Ω (squeezeKey M κ) := by
  classical
  have mem : ∀ s ω v, (ofLex (κ s ω v)).1 ∈ Finset.univ.image fun v => (ofLex (κ s ω v)).1 :=
    fun s ω v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  refine ⟨hg.toCausal.squeeze hM hpos hle, fun s ω hω => ?_, fun s ω hω x => ?_,
    fun s ω hω x => ?_, fun s ω hω x y l hl => ?_, hg.obs_lt, hg.other⟩
  · refine CSTN.squeeze_eq_zero fun a ha => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
    exact (hg.zero s ω hω).trans_le (hg.nonneg s ω hω v)
  · exact CSTN.squeeze_nonneg hM.le (mem s ω x)
  · exact (CSTN.squeeze_le_nsmul hM.le (mem s ω x) Finset.card_image_le).trans hH
  · exact CSTN.squeeze_le_add hM.le (mem s ω x) (mem s ω y) (hc x y l) (hg.meets s ω hω x y l hl)

end Horizon

/-! ### All durations -/

/-- The situations in which every duration is the least or the greatest one of its link. -/
private abbrev extremes (N : CSTNU V P K G) : Set (K → G) :=
  {ω | ∀ k, ω k = N.lower k ∨ ω k = N.upper k}

omit [IsOrderedAddMonoid G] in
private theorem Good.mono {h : G} {Ω' : Set (K → G)} (hg : N.Good h Ω κ) (hs : Ω' ⊆ Ω) :
    N.Good h Ω' κ where
  follows s ω hω := hg.follows s ω (hs hω)
  causal s s' ω hω ω' hω' := hg.causal s s' ω (hs hω) ω' (hs hω')
  zero s ω hω := hg.zero s ω (hs hω)
  nonneg s ω hω := hg.nonneg s ω (hs hω)
  le s ω hω := hg.le s ω (hs hω)
  meets s ω hω := hg.meets s ω (hs hω)
  obs_lt s ω hω := hg.obs_lt s ω (hs hω)
  other s ω hω := hg.other s ω (hs hω)

private theorem Good.interp [DecidableEq K] [Finite V] {h : G} (hg : N.Good h Ω κ)
    (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) {k : K} {x y : G} (hxy : x ≤ y) :
    N.Good h {ω | x ≤ ω k ∧ ω k ≤ y ∧ Function.update ω k x ∈ Ω ∧ Function.update ω k y ∈ Ω}
      (interp κ k x y) where
  toCausal := hg.toCausal.interp hpos hxy
  zero := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩
    simp [CSTNU.interp, fst_min, shift, hg.zero s _ h₁, hg.zero s _ h₂, hx]
  nonneg := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩ v
    simp only [CSTNU.interp, fst_min, shift, ofLex_toLex]
    exact le_min (hg.nonneg s _ h₂ v) (add_nonneg (hg.nonneg s _ h₁ v) (sub_nonneg.mpr hx))
  le := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩ v
    simp only [CSTNU.interp, fst_min]
    exact (min_le_left _ _).trans (hg.le s _ h₂ v)
  meets := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩ u v l hl
    have m₁ := hg.meets s _ h₁ u v l hl
    have m₂ := hg.meets s _ h₂ u v l hl
    simp only [CSTNU.interp, fst_min, shift, ofLex_toLex]
    cases hc : N.con u v l with
    | top => simp
    | coe w =>
      rw [hc] at m₁ m₂
      norm_cast at m₁ m₂ ⊢
      rw [← min_add_add_right]
      exact min_le_min m₂ (by rw [add_right_comm]; gcongr)
  obs_lt := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩ p
    unfold CSTNU.interp
    rcases min_choice (κ s (Function.update ω k y) (N.obs p))
      (shift (ω k - x) (κ s (Function.update ω k x) (N.obs p))) with e | e <;> rw [e]
    · exact hg.obs_lt s _ h₂ p
    · exact hg.obs_lt s _ h₁ p
  other := by
    rintro s ω ⟨hx, hy, h₁, h₂⟩ v hv hv'
    unfold CSTNU.interp
    rcases min_choice (κ s (Function.update ω k y) v)
      (shift (ω k - x) (κ s (Function.update ω k x) v)) with e | e <;> rw [e]
    · exact hg.other s _ h₂ v hv hv'
    · exact hg.other s _ h₁ v hv hv'

private theorem Good.all [Finite V] [Finite K] {h : G} (hN : N.WellFormed)
    (hg : N.Good h N.extremes κ) : ∃ κ', N.Good h {ω | N.links.IsSituation ω} κ' := by
  classical
  have := Fintype.ofFinite K
  suffices H : ∀ S : Finset K, ∃ κ', N.Good h {ω | N.links.IsSituation ω ∧
      ∀ k ∉ S, ω k = N.lower k ∨ ω k = N.upper k} κ' by
    obtain ⟨κ', h'⟩ := H Finset.univ
    exact ⟨κ', h'.mono fun ω hω => ⟨hω, by simp⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨κ, hg.mono fun ω hω k => hω.2 k (by simp)⟩
  | insert k S hk ih =>
    obtain ⟨κ', h'⟩ := ih
    refine ⟨_, (h'.interp (k := k) (fun ω hω j => (hN.lower_pos j).trans_le (hω.1 j).1)
      (hN.lower_le_upper k)).mono ?_⟩
    rintro ω ⟨hs, hω⟩
    have upd : ∀ c, N.lower k ≤ c → c ≤ N.upper k → (c = N.lower k ∨ c = N.upper k) →
        N.links.IsSituation (Function.update ω k c) ∧ ∀ j ∉ S, Function.update ω k c j = N.lower j ∨
          Function.update ω k c j = N.upper j := fun c h₁ h₂ h₃ => by
      refine ⟨fun j => ?_, fun j hj => ?_⟩ <;> by_cases hjk : j = k
      · subst hjk; simp [h₁, h₂]
      · simpa [hjk] using hs j
      · subst hjk; simpa using h₃
      · simpa [hjk] using hω j (by simp [hjk, hj])
    exact ⟨(hs k).1, (hs k).2, upd _ le_rfl (hN.lower_le_upper k) (.inl rfl),
      upd _ (hN.lower_le_upper k) le_rfl (.inr rfl)⟩

omit [IsOrderedAddMonoid G] in
private theorem extremes_pos (hN : N.WellFormed) : ∀ ω ∈ N.extremes, ∀ k, 0 < ω k := by
  intro ω hω k
  rcases hω k with e | e <;> rw [e]
  · exact hN.lower_pos k
  · exact (hN.lower_pos k).trans_le (hN.lower_le_upper k)

/-- **It is enough to control the least and the greatest durations.** This is
`STNU.isDynamicallyControllableOn_extremes_iff` for networks with observations and a horizon. -/
theorem isDynamicallyControllableOn_extremes_iff [Finite V] {h : G} (hN : N.WellFormed) :
    N.IsDynamicallyControllableOn h {ω | ∀ k, ω k = N.lower k ∨ ω k = N.upper k} ↔
      N.IsDynamicallyControllable h := by
  change N.IsDynamicallyControllableOn h N.extremes ↔ _
  have : Finite K := Finite.of_injective _ hN.tgt_injective
  constructor
  · rintro ⟨σ, hv, hd⟩
    obtain ⟨κ', h'⟩ := (good_key hN.obs_injective hN.obs_ne_tgt hv hd).all hN
    exact h'.controllable hN.obs_injective hN.obs_ne_tgt
      fun ω hω k => (hN.lower_pos k).trans_le (hω k).1
  · rintro ⟨σ, hv, hd⟩
    have hs : N.extremes ⊆ {ω | N.links.IsSituation ω} := fun ω hω k => by
      rcases hω k with e | e <;> simp [e, hN.lower_le_upper k]
    exact ⟨σ, ⟨fun ω hω => hv.viable ω (hs hω), fun ω hω => hv.follows ω (hs hω)⟩,
      fun ω hω => hd.injective ω (hs hω), fun ω hω => hd.coherent ω (hs hω),
      fun s₁ s₂ ω₁ h₁ ω₂ h₂ => hd.dynamic s₁ s₂ ω₁ (hs h₁) ω₂ (hs h₂)⟩

/-! ### Conversion to a conditional network -/

/-- A conditional network has no links. -/
private def ofCSTN (M : CSTN V P G) : CSTNU V P Empty G :=
  { M with act := Empty.elim, tgt := Empty.elim, lower := Empty.elim, upper := Empty.elim }

omit [IsOrderedAddMonoid G] in
private theorem ofCSTN_iff {M : CSTN V P G} {h : G} :
    (ofCSTN M).IsDynamicallyControllableOn h Set.univ ↔ M.IsDynamicallyConsistent h := by
  have hc : ∀ x, ¬ (ofCSTN M).links.IsContingent x := fun x ⟨k, _⟩ => k.elim
  constructor
  · rintro ⟨σ, hv, hd⟩
    refine ⟨σ Empty.elim, hv.viable _ trivial, hd.injective _ trivial, hd.coherent _ trivial, ?_⟩
    exact fun s₁ s₂ x hx => hd.dynamic s₁ s₂ _ trivial _ trivial x (hc x) hx
      (by ext ⟨k, _⟩; exact k.elim)
  · rintro ⟨σ, hv, hd⟩
    exact ⟨fun _ => σ, ⟨fun _ _ => hv, fun _ _ _ k => k.elim⟩, fun _ _ => hd.injective,
      fun _ _ => hd.coherent, fun s₁ s₂ _ _ _ _ x _ hx _ => hd.dynamic s₁ s₂ x hx⟩

section Convert
variable [DecidableEq K]

/-- The label that only says that the new proposition of `k` is `b`. -/
@[expose] def onlyLabel (k : K) (b : Bool) : P ⊕ K → Option Bool
  | .inl _ => none
  | .inr k' => if k' = k then some b else none

private theorem sat_only {s : P ⊕ K → Bool} {k : K} {b : Bool} {l : P ⊕ K → Option Bool}
    (hl : ∀ p, l p = onlyLabel k b p) : CSTN.Sat s l ↔ s (.inr k) = b := by
  constructor
  · intro h; exact h _ _ (by simp [hl, onlyLabel])
  · rintro h (p | j) c hc
    · simp [hl, onlyLabel] at hc
    · obtain ⟨rfl, rfl⟩ : j = k ∧ b = c := by simpa [hl, onlyLabel] using hc
      exact h

variable [DecidableEq V] [Fintype P] [Fintype K]

/-- Every link `k` gets an observation `inr k`, made exactly `lower k` after the activation. If the
result is `true`, the link ends then, and otherwise after `upper k`. -/
@[expose] def toConditional (N : CSTNU V P K G) : CSTN (V ⊕ K) (P ⊕ K) G where
  zero := .inl N.zero
  obs := Sum.map N.obs id
  con x y l := match x, y with
    | .inl i, .inl j => if ∀ k, l (.inr k) = none then N.con i j (l ∘ .inl) else ⊤
    | .inl i, .inr k =>
      if ∀ p, l p = none then
        (if i = N.act k then (N.lower k : WithTop G) else ⊤) ⊓ (if i = N.tgt k then 0 else ⊤)
      else if i = N.tgt k ∧ ∀ p, l p = onlyLabel k false p then ↑(N.lower k - N.upper k) else ⊤
    | .inr k, .inl j =>
      if ∀ p, l p = none then
        (if j = N.act k then ((-N.lower k : G) : WithTop G) else ⊤) ⊓
          (if j = N.tgt k then ↑(N.upper k - N.lower k) else ⊤)
      else if j = N.tgt k ∧ ∀ p, l p = onlyLabel k true p then 0 else ⊤
    | .inr _, .inr _ => ⊤

private theorem le_add_inf {t u : G} {a b : WithTop G} (h₁ : (t : WithTop G) ≤ u + a)
    (h₂ : (t : WithTop G) ≤ u + b) : (t : WithTop G) ≤ u + a ⊓ b := by
  rw [← min_add_add_left]
  exact le_min h₁ h₂

private theorem meets_iff (hle : ∀ k, N.lower k ≤ N.upper k) {s : P ⊕ K → Bool} {τ : V ⊕ K → G} :
    (∀ x y l, CSTN.Sat s l → (τ y : WithTop G) ≤ τ x + N.toConditional.con x y l) ↔
      (∀ i j l, CSTN.Sat (s ∘ .inl) l →
        (τ (.inl j) : WithTop G) ≤ τ (.inl i) + N.con i j l) ∧
      ∀ k, τ (.inr k) = τ (.inl (N.act k)) + N.lower k ∧
        τ (.inl (N.tgt k)) = τ (.inl (N.act k)) + if s (.inr k) then N.lower k else N.upper k := by
  constructor
  · intro H
    refine ⟨fun i j l hl => ?_, fun k => ?_⟩
    · have := H (.inl i) (.inl j) (Sum.elim l fun _ => none) (by
        rintro (p | k) b hb
        · exact hl p b hb
        · simp at hb)
      simpa [toConditional] using this
    · have h₀ : CSTN.Sat s (fun _ => none) := by simp [CSTN.Sat]
      have a₁ := H (.inl (N.act k)) (.inr k) _ h₀
      have a₂ := H (.inr k) (.inl (N.act k)) _ h₀
      have a₃ := H (.inl (N.tgt k)) (.inr k) _ h₀
      have a₄ := H (.inr k) (.inl (N.tgt k)) _ h₀
      simp only [toConditional, implies_true, ite_true] at a₁ a₂ a₃ a₄
      replace a₁ := a₁.trans (add_le_add_right inf_le_left _)
      replace a₂ := a₂.trans (add_le_add_right inf_le_left _)
      replace a₃ := a₃.trans (add_le_add_right inf_le_right _)
      replace a₄ := a₄.trans (add_le_add_right inf_le_right _)
      simp only [add_zero] at a₁ a₂ a₃ a₄
      norm_cast at a₁ a₂ a₃ a₄
      have e : τ (.inr k) = τ (.inl (N.act k)) + N.lower k :=
        le_antisymm a₁ (by simpa [← sub_eq_add_neg, le_sub_iff_add_le] using a₂)
      refine ⟨e, ?_⟩
      have hne : ∀ b, ¬ ∀ p, (onlyLabel k b : P ⊕ K → Option Bool) p = none :=
        fun b h => by simpa [onlyLabel] using h (.inr k)
      cases hs : s (.inr k) with
      | true =>
        have := H (.inr k) (.inl (N.tgt k)) (onlyLabel k true) ((sat_only fun _ => rfl).mpr hs)
        simp only [toConditional, hne, ite_false, true_and, implies_true, ite_true,
          add_zero] at this
        norm_cast at this
        simpa [e] using le_antisymm this a₃
      | false =>
        have := H (.inl (N.tgt k)) (.inr k) (onlyLabel k false) ((sat_only fun _ => rfl).mpr hs)
        simp only [toConditional, hne, ite_false, true_and, implies_true, ite_true] at this
        norm_cast at this
        rw [e] at this a₄
        simp only [Bool.false_eq_true, ite_false]
        refine le_antisymm (a₄.trans_eq (by abel)) ?_
        have := add_le_add_right this (N.upper k - N.lower k)
        convert this using 1 <;> abel
  · rintro ⟨H, hk⟩ x y l hl
    rcases x with i | k <;> rcases y with j | k'
    · simp only [toConditional]
      split_ifs with h
      · exact H i j _ fun p b hb => hl _ b hb
      · simp
    · obtain ⟨e₁, e₂⟩ := hk k'
      simp only [toConditional]
      by_cases h : ∀ p, l p = none
      · rw [ite_eq_left h]
        refine le_add_inf ?_ ?_ <;> split_ifs with hi <;> try simp only [add_top, le_top]
        · rw [hi, e₁]; norm_cast
        · rw [hi, e₁, e₂, add_zero]; norm_cast
          split_ifs
          · exact le_rfl
          · exact add_le_add_right (hle k') _
      · rw [ite_eq_right h]
        split_ifs with h'
        · have hs := (sat_only h'.2).mp hl
          rw [h'.1, e₁, e₂, hs]; norm_cast
          simp
        · simp
    · obtain ⟨e₁, e₂⟩ := hk k
      simp only [toConditional]
      by_cases h : ∀ p, l p = none
      · rw [ite_eq_left h]
        refine le_add_inf ?_ ?_ <;> split_ifs with hi <;> try simp only [add_top, le_top]
        · rw [hi, e₁]; norm_cast; simp
        · rw [hi, e₁, e₂]; norm_cast
          rw [add_add_sub_cancel]
          split_ifs
          · exact add_le_add_right (hle k) _
          · exact le_rfl
      · rw [ite_eq_right h]
        split_ifs with h'
        · have hs := (sat_only h'.2).mp hl
          rw [h'.1, e₁, e₂, hs, add_zero]; norm_cast
        · simp
    · simp [toConditional]

/-- The next place in the same instant. -/
private def up (u : G ×ₗ ℕ∞) : G ×ₗ ℕ∞ := toLex ((ofLex u).1, (ofLex u).2 + 1)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem up_lt {u v : G ×ₗ ℕ∞} (h : u < v) : up u < up v := by
  rw [Prod.Lex.lt_iff] at h ⊢
  rcases h with h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr ⟨h, (ENat.add_lt_add_iff_right (by simp)).mpr h'⟩

/-- The durations that the new propositions stand for. -/
private def dur (N : CSTNU V P K G) (s : P ⊕ K → Bool) (k : K) : G :=
  if s (.inr k) then N.lower k else N.upper k

omit [DecidableEq V] [DecidableEq K] [Fintype P] [Fintype K] [AddCommGroup G]
  [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem dur_mem (s : P ⊕ K → Bool) : N.dur s ∈ N.extremes := fun k => by
  unfold dur; split_ifs <;> simp

open Classical in
/-- Keys for the converted network. -/
private noncomputable def toKey (N : CSTNU V P K G) (κ : (P → Bool) → (K → G) → V → G ×ₗ ℕ∞)
    (s : P ⊕ K → Bool) : V ⊕ K → G ×ₗ ℕ∞
  | .inl v => if N.links.IsContingent v then toLex ((ofLex (κ (s ∘ .inl) (N.dur s) v)).1, ⊤)
      else up (κ (s ∘ .inl) (N.dur s) v)
  | .inr k => toLex ((ofLex (κ (s ∘ .inl) (N.dur s) (N.act k))).1 + N.lower k, 1)

private theorem good_toKey [Finite V] {h : G} (hN : N.WellFormed) (hg : N.Good h N.extremes κ) :
    (ofCSTN N.toConditional).Good h Set.univ fun s _ => N.toKey κ s := by
  have hpos := extremes_pos hN
  have hot' : ∀ p, ¬ N.links.IsContingent (N.obs p) := fun p ⟨k, hk⟩ => hN.obs_ne_tgt p k hk.symm
  have t_inl : ∀ s v, (ofLex (N.toKey κ s (.inl v))).1 = (ofLex (κ (s ∘ .inl) (N.dur s) v)).1 :=
    fun s v => by by_cases hv : N.links.IsContingent v <;> simp [toKey, hv, up]
  have t_inr : ∀ s k, (ofLex (N.toKey κ s (.inr k))).1 =
      (ofLex (κ (s ∘ .inl) (N.dur s) (N.act k))).1 + N.lower k := fun s k => rfl
  have t_tgt : ∀ s k, (ofLex (κ (s ∘ .inl) (N.dur s) (N.tgt k))).1 =
      (ofLex (κ (s ∘ .inl) (N.dur s) (N.act k))).1 + N.dur s k := fun s k => by
    rw [hg.follows _ _ (dur_mem s)]; rfl
  have lo_le : ∀ s k, N.lower k ≤ N.dur s k := fun s k => by
    unfold dur; split_ifs
    · exact le_rfl
    · exact hN.lower_le_upper k
  -- What is below `u` in the original is below `up u` in the conversion.
  have obs_lt : ∀ s p u, κ (s ∘ .inl) (N.dur s) (N.obs p) < u →
      N.toKey κ s (.inl (N.obs p)) < up u := fun s p u hu => by
    simp only [toKey, hot', ite_false]
    exact up_lt hu
  have link_lt : ∀ s k u, κ (s ∘ .inl) (N.dur s) (N.tgt k) < u →
      N.toKey κ s (.inr k) < up u := fun s k u hu => by
    have h₁ : toLex ((ofLex (κ (s ∘ .inl) (N.dur s) (N.act k))).1 + N.lower k, (0 : ℕ∞)) < u := by
      refine lt_of_le_of_lt ?_ hu
      rw [hg.follows _ _ (dur_mem s), Prod.Lex.le_iff]
      rcases (lo_le s k).lt_or_eq with e | e
      · exact .inl (add_lt_add_right e _)
      · exact .inr ⟨by simp [e], le_rfl⟩
    simpa [up, toKey] using up_lt h₁
  constructor
  · constructor
    · exact fun _ _ _ k => k.elim
    · intro s s' _ _ _ _ x _ hall hp _
      -- Information in the conversion gives the information in the original.
      have info : ∀ u, up u ≤ N.toKey κ s x →
          (∀ p, κ (s ∘ .inl) (N.dur s) (N.obs p) < u → κ (s' ∘ .inl) (N.dur s') (N.obs p) < u →
            (s ∘ .inl) p = (s' ∘ .inl) p) ∧
          ∀ k, κ (s ∘ .inl) (N.dur s) (N.tgt k) < u ∨ κ (s' ∘ .inl) (N.dur s') (N.tgt k) < u →
            N.dur s k = N.dur s' k := fun u hu => by
        refine ⟨fun p h₁ _ => hp (.inl p) ((obs_lt s p u h₁).trans_le hu), fun k hk => ?_⟩
        have hlt : N.toKey κ s (.inr k) < N.toKey κ s x := by
          rcases hk with hk | hk
          · exact (link_lt s k u hk).trans_le hu
          · have := (link_lt s' k u hk).trans_le hu
            exact hall (.inr k) (.inr this) ▸ this
        have : s (.inr k) = s' (.inr k) := hp (.inr k) hlt
        simp [dur, this]
      rcases x with v | k
      · by_cases hv : N.links.IsContingent v
        · obtain ⟨k, rfl⟩ := hv
          have hc : N.links.IsContingent (N.tgt k) := ⟨k, rfl⟩
          have e : N.dur s k = N.dur s' k := by
            have : s (.inr k) = s' (.inr k) := hp (.inr k) (by
              change N.toKey κ s (.inr k) < N.toKey κ s (.inl (N.tgt k))
              simp only [toKey, hc, ite_true, t_tgt]
              rw [Prod.Lex.lt_iff]
              rcases (lo_le s k).lt_or_eq with e | e
              · exact .inl (add_lt_add_right e _)
              · exact .inr ⟨by simp [e], by simp⟩)
            simp [dur, this]
          obtain ⟨i₁, i₂⟩ := info (κ (s ∘ .inl) (N.dur s) (N.tgt k)) (by
            simp only [toKey, hc, ite_true]
            exact Prod.Lex.le_iff.mpr (.inr ⟨rfl, le_top⟩))
          have := hg.agree hpos (dur_mem s) (dur_mem s') i₁ i₂
            (.inl (hg.act_lt (dur_mem s) (hpos _ (dur_mem s) k)))
          simp only [toKey, hc, ite_true, t_tgt, this, e]
        · obtain ⟨i₁, i₂⟩ := info (κ (s ∘ .inl) (N.dur s) v) (by simp [toKey, hv])
          have := hg.agree_at hpos (dur_mem s) (dur_mem s') hv i₁ i₂
          simp only [toKey, hv, ite_false, this]
      · obtain ⟨i₁, i₂⟩ := info
          (toLex ((ofLex (κ (s ∘ .inl) (N.dur s) (N.act k))).1 + N.lower k, 0))
          (by simp [up, toKey])
        have := hg.agree hpos (dur_mem s) (dur_mem s') i₁ i₂ (x := N.act k)
          (.inl (Prod.Lex.lt_iff.mpr (.inl (lt_add_of_pos_right _ (hN.lower_pos k)))))
        simp only [toKey, this]
  · exact fun s _ _ => (t_inl s _).trans (hg.zero _ _ (dur_mem s))
  · rintro s _ _ (v | k)
    · exact (hg.nonneg _ _ (dur_mem s) v).trans_eq (t_inl s v).symm
    · exact add_nonneg (hg.nonneg _ _ (dur_mem s) _) (hN.lower_pos k).le
  · rintro s _ _ (v | k)
    · exact (t_inl s v).trans_le (hg.le _ _ (dur_mem s) v)
    · refine le_trans ?_ ((t_tgt s k).symm.trans_le (hg.le _ _ (dur_mem s) (N.tgt k)))
      exact add_le_add_right (lo_le s k) _
  · intro s _ _
    refine (meets_iff (τ := fun x => (ofLex (N.toKey κ s x)).1) hN.lower_le_upper).mpr
      ⟨fun i j l hl => ?_, fun k => ?_⟩
    · simpa only [t_inl] using hg.meets _ _ (dur_mem s) i j l hl
    · simp [t_inl, t_inr, t_tgt, dur]
  · rintro s _ _ (p | k)
    · change (ofLex (N.toKey κ s (.inl (N.obs p)))).2 < ⊤
      simp only [toKey, hot', ite_false, up, ofLex_toLex]
      exact WithTop.add_lt_top.mpr ⟨hg.obs_lt _ _ (dur_mem s) p, ENat.natCast_lt_top 1⟩
    · change (1 : ℕ∞) < ⊤
      simp
  · rintro s _ _ (v | k) _ hx
    · by_cases hv : N.links.IsContingent v
      · simp [toKey, hv]
      · have := hg.other (s ∘ .inl) _ (dur_mem s) v hv fun p hp => hx (.inl p) (congrArg Sum.inl hp)
        simp [toKey, hv, up, this]
    · exact absurd rfl (hx (.inr k))

open Classical in
/-- Keys for the original network. -/
private noncomputable def ofKey (N : CSTNU V P K G) (κ : (P ⊕ K → Bool) → V ⊕ K → G ×ₗ ℕ∞)
    (s : P → Bool) (ω : K → G) (v : V) : G ×ₗ ℕ∞ :=
  if N.links.IsContingent v then
    toLex ((ofLex (κ (Sum.elim s fun k => decide (ω k = N.lower k)) (.inl v))).1, 0)
  else κ (Sum.elim s fun k => decide (ω k = N.lower k)) (.inl v)

private theorem good_ofKey [Finite V] {h : G} (hN : N.WellFormed)
    {κ : (P ⊕ K → Bool) → V ⊕ K → G ×ₗ ℕ∞}
    (hg : (ofCSTN N.toConditional).Good h Set.univ fun s _ => κ s) :
    N.Good h N.extremes (N.ofKey κ) := by
  have hot' : ∀ p, ¬ N.links.IsContingent (N.obs p) := fun p ⟨k, hk⟩ => hN.obs_ne_tgt p k hk.symm
  let ext : (P → Bool) → (K → G) → P ⊕ K → Bool := fun s ω =>
    Sum.elim s fun k => decide (ω k = N.lower k)
  have t : ∀ s ω v, (ofLex (N.ofKey κ s ω v)).1 = (ofLex (κ (ext s ω) (.inl v))).1 :=
    fun s ω v => by
      unfold ofKey
      split_ifs <;> rfl
  have m := fun s => (meets_iff (τ := fun x => (ofLex (κ s x)).1) hN.lower_le_upper).mp
    (hg.meets s Empty.elim trivial)
  have d : ∀ s, ∀ ω ∈ N.extremes, ∀ k,
      (if ext s ω (.inr k) then N.lower k else N.upper k) = ω k := fun s ω hω k => by
    by_cases e : ω k = N.lower k
    · simp [ext, e]
    · rw [show ext s ω (.inr k) = false from decide_eq_false e]
      simpa using ((hω k).resolve_left e).symm
  constructor
  · constructor
    · intro s ω hω k
      have := (m (ext s ω)).2 k
      rw [d s ω hω] at this
      rw [t, ← this.2, ofKey, ite_eq_left ⟨k, rfl⟩]
    · intro s s' ω hω ω' hω' x hx hall hp hk
      have kx : ∀ s ω, N.ofKey κ s ω x = κ (ext s ω) (.inl x) := fun s ω => by simp [ofKey, hx, ext]
      have ko : ∀ s ω p, N.ofKey κ s ω (N.obs p) = κ (ext s ω) (.inl (N.obs p)) := fun s ω p => by
        simp [ofKey, hot', ext]
      -- If a link ends at once, this is known as soon as its observation is made.
      have ended : ∀ (r : P → Bool) (η : K → G), η ∈ N.extremes → ∀ k b, η k = N.lower k →
          κ (ext r η) (.inr k) < b → N.ofKey κ r η (N.tgt k) < b := fun r η hη k b e hlt => by
        refine lt_of_le_of_lt ?_ hlt
        have hc := (m (ext r η)).2 k
        rw [d r η hη, e] at hc
        rw [ofKey, ite_eq_left ⟨k, rfl⟩, Prod.Lex.le_iff]
        exact .inr ⟨hc.2.trans hc.1.symm, by simp⟩
      rw [kx, kx]
      rw [kx] at hall hp hk
      refine hg.agree_at (fun _ _ k => k.elim) (ω := Empty.elim) (ω' := Empty.elim) trivial trivial
        (fun ⟨k, _⟩ => k.elim) ?_ fun k => k.elim
      rintro (p | k) h₁ h₂
      · exact hp p (ko .. ▸ h₁)
      · change decide _ = decide _
        by_cases e : ω k = N.lower k
        · rw [hk k (ended s ω hω k _ e h₁)]
        · by_cases e' : ω' k = N.lower k
          · have hl := ended s' ω' hω' k _ e' h₂
            have := hall _ (.inr hl) ▸ hl
            exact absurd ((hk k this).trans e') e
          · simp [e, e']
  · exact fun s ω hω => (t s ω _).trans (hg.zero _ Empty.elim trivial)
  · exact fun s ω hω v => (hg.nonneg _ Empty.elim trivial (.inl v)).trans_eq (t s ω v).symm
  · exact fun s ω hω v => (t s ω v).trans_le (hg.le _ Empty.elim trivial (.inl v))
  · intro s ω hω i j l hl
    rw [t, t]
    exact (m (ext s ω)).1 i j l hl
  · intro s ω hω p
    simp only [ofKey, hot', ite_false]
    exact hg.obs_lt _ Empty.elim trivial (.inl p)
  · intro s ω hω v hv hx
    simp only [ofKey, hv, ite_false]
    refine hg.other _ Empty.elim trivial (.inl v) (fun ⟨k, _⟩ => k.elim) ?_
    rintro (p | k) hp
    · exact hx p (Sum.inl_injective hp)
    · exact absurd hp (by simp [ofCSTN, toConditional])

/-- **Uncertain durations can be replaced by observations.** -/
theorem toConditional_iff [Finite V] {h : G} (hN : N.WellFormed) :
    N.toConditional.IsDynamicallyConsistent h ↔ N.IsDynamicallyControllable h := by
  have ho : Function.Injective (ofCSTN N.toConditional).obs :=
    hN.obs_injective.sumMap Function.injective_id
  rw [← isDynamicallyControllableOn_extremes_iff hN, ← ofCSTN_iff]
  constructor
  · rintro ⟨σ, hv, hd⟩
    have hg := good_key ho (fun _ k => k.elim) hv hd
    have e : (ofCSTN N.toConditional).key σ =
        fun s _ => (ofCSTN N.toConditional).key σ s Empty.elim := by
      funext s ω
      rw [Subsingleton.elim ω Empty.elim]
    exact (good_ofKey hN (e ▸ hg)).controllable hN.obs_injective hN.obs_ne_tgt (extremes_pos hN)
  · rintro ⟨σ, hv, hd⟩
    exact (good_toKey hN (good_key hN.obs_injective hN.obs_ne_tgt hv hd)).controllable ho
      (fun _ k => k.elim) fun _ _ k => k.elim

end Convert

/-- **A long enough horizon makes no difference.** Let `M` be at least every greatest duration, and
let no constraint have a bound below `-M`. If a network with `n` time-points has a viable dynamic
strategy, then it has one that ends by `(n - 1) • M`. -/
theorem isDynamicallyControllable_iff_exists [Finite V] (hN : N.WellFormed) {M H : G} (hM : 0 ≤ M)
    (hc : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hu : ∀ k, N.upper k ≤ M)
    (hH : (Nat.card V - 1) • M ≤ H) :
    N.IsDynamicallyControllable H ↔ ∃ h, N.IsDynamicallyControllable h := by
  classical
  have := Fintype.ofFinite V
  rcases hM.eq_or_lt with rfl | hM
  · -- There are no links and no delays, so everything can be executed at `0`.
    have : IsEmpty K := ⟨fun k =>
      absurd ((hN.lower_pos k).trans_le (hN.lower_le_upper k)) (not_lt.mpr (hu k))⟩
    have : Finite P := Finite.of_injective _ hN.obs_injective
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
    refine ⟨fun h => ⟨H, h⟩, fun _ => ⟨fun _ => ⟨fun _ _ => 0, fun _ p => e p⟩,
      ⟨fun _ _ => ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => by simpa using hH,
        fun _ x y l _ => by simpa using hc x y l⟩, fun _ _ _ => isEmptyElim⟩,
      ⟨fun _ _ _ => Fin.val_injective.comp e.injective, fun _ _ _ _ _ h => absurd h (lt_irrefl _),
        fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩⟩
  · refine ⟨fun h => ⟨H, h⟩, fun ⟨h, σ, hv, hd⟩ => ?_⟩
    have hpos : ∀ ω ∈ {ω | N.links.IsSituation ω}, ∀ k, 0 < ω k := fun ω hω k =>
      (hN.lower_pos k).trans_le (hω k).1
    have : Finite K := Finite.of_injective _ hN.tgt_injective
    rw [Nat.card_eq_fintype_card] at hH
    exact ((good_key hN.obs_injective hN.obs_ne_tgt hv hd).squeeze hM hpos
      (fun ω hω k => (hω k).2.trans (hu k)) hc hH).controllable hN.obs_injective hN.obs_ne_tgt hpos

end CSTNU

end Cslib.Algorithms.TemporalNetworks
