/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.StrictHorizon
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Push

/-!
# Strategies of conditional temporal networks as a game

A dynamic strategy for a conditional temporal network assigns times to all scenarios at once. This
file shows that there is one exactly if the planner wins a game against nature with at most one
round for each time-point. In a round, the planner names the next time and the time-points that are
executed then, and nature answers with the values that these reveal. The planner wins if everything
has been executed and the times meet the goal.

The time of a round has to be later than that of the round before (`(· < ·)`) if an observation can
only be used later, as for `LabeledCSTN`. It can be the same time (`(· ≤ ·)`) if an observation can
be used at once, as for `CSTN`.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.ObservationGame.Wins`: the planner wins from a position within
  a number of rounds.
* `Cslib.Algorithms.TemporalNetworks.OnlyUsesPast`: times only depend on what is observed earlier.
* `Cslib.Algorithms.TemporalNetworks.LabeledCSTN.ShowsExecuted`,
  `Cslib.Algorithms.TemporalNetworks.LabeledCSTN.fill`: times for everything, also for what is not
  executed.

## Main results

* `Cslib.Algorithms.TemporalNetworks.LabeledCSTN.isDynamic_iff_onlyUsesPast`: this is what it means
  for a strategy to be dynamic, if everything is executed in all scenarios.
* `Cslib.Algorithms.TemporalNetworks.LabeledCSTN.isDynamic_of_showsExecuted`,
  `Cslib.Algorithms.TemporalNetworks.LabeledCSTN.IsDynamic.onlyUsesPast_fill`: if time-points have
  labels, what is not executed can get a late time.
* `Cslib.Algorithms.TemporalNetworks.CSTN.IsDynamic.of_monotone`: strategies with other times.
* `Cslib.Algorithms.TemporalNetworks.ObservationGame.wins_lt_iff`: strategies and wins, if an
  observation can only be used later.
* `Cslib.Algorithms.TemporalNetworks.ObservationGame.wins_le_iff`: strategies and wins, if an
  observation can be used at the same time.

## References

* [Cairo and Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks is
  PSPACE-complete*][CairoRizzi2016], Section IV. The paper searches for a strategy recursively,
  with a similar choice of the next time and what is executed then.
* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Theorem 19, for `LabeledCSTN.fill`.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

variable {V P K : Type*}

/-- Times only depend on what is observed earlier: if two scenarios agree on everything that is
observed before `x`, they execute `x` at the same time. -/
@[expose] def OnlyUsesPast [LT K] (obs : P → V) (σ : (P → Bool) → V → K) : Prop :=
  ∀ s s' x, (∀ p, σ s (obs p) < σ s x → s' p = s p) → σ s' x = σ s x

/-- If everything is executed in all scenarios, a strategy is dynamic if and only if it only uses
the past. -/
theorem LabeledCSTN.isDynamic_iff_onlyUsesPast [LinearOrder K] [Finite V] {N : LabeledCSTN V P K}
    (hN : ∀ s x, N.IsExecuted s x) {σ : (P → Bool) → V → K} :
    N.IsDynamic σ ↔ OnlyUsesPast N.obs σ := by
  refine ⟨fun h s s' x hs => (h s s' x (hN s x) (h.history_eq s s' _ fun p _ => hs p)).2,
    fun h s s' x _ he => ⟨hN s' x, h s s' x fun p hp => ?_⟩⟩
  exact ((Set.ext_iff.mp he (p, s p)).mp ⟨rfl, hN s _, hp⟩).1.symm

/-- The times show what is executed in the scenario `s`: every time-point that is executed comes
later than the observations in its label, and earlier than everything that is not executed. -/
@[expose] def LabeledCSTN.ShowsExecuted [LT K] (N : LabeledCSTN V P K) (s : P → Bool)
    (t : V → K) : Prop :=
  ∀ x, N.IsExecuted s x → (∀ p, N.label x p ≠ none → t (N.obs p) < t x) ∧
    ∀ y, ¬ N.IsExecuted s y → t x < t y

/-- A strategy that only uses the past is dynamic if its times show what is executed. -/
theorem LabeledCSTN.isDynamic_of_showsExecuted [LinearOrder K] {N : LabeledCSTN V P K}
    {σ : (P → Bool) → V → K} (h : OnlyUsesPast N.obs σ) (hs : ∀ s, N.ShowsExecuted s (σ s)) :
    N.IsDynamic σ := by
  intro s₁ s₂ x hx he
  have hag : ∀ p, σ s₁ (N.obs p) < σ s₁ x → s₂ p = s₁ p := fun p hp => by
    have hex : N.IsExecuted s₁ (N.obs p) := by
      by_contra hn
      exact ((hs s₁ x hx).2 _ hn).not_gt hp
    exact ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, hex, hp⟩).1.symm
  exact ⟨fun p b hb => (hag p ((hs s₁ x hx).1 p (by simp [hb]))).trans (hx p b hb),
    h s₁ s₂ x hag⟩

open Classical in
/-- The times of a strategy, with the time `B` for everything that is not executed. This is how
[CairoHunsbergerPosenatoRizzi2017, Theorem 19][CairoHunsbergerPosenatoRizzi2017] extends a strategy,
with a time just after the horizon. -/
@[expose] noncomputable def LabeledCSTN.fill (N : LabeledCSTN V P K) (B : K)
    (σ : (P → Bool) → V → K) (s : P → Bool) (x : V) : K :=
  if N.IsExecuted s x then σ s x else B

/-- A dynamic strategy still only uses the past if everything that is not executed gets the same
late time, and then its times show what is executed. -/
theorem LabeledCSTN.IsDynamic.onlyUsesPast_fill [LinearOrder K] [Finite V]
    {N : LabeledCSTN V P K} {σ : (P → Bool) → V → K} (h : N.IsDynamic σ) {B : K}
    (hB : ∀ s x, N.IsExecuted s x → σ s x < B) :
    OnlyUsesPast N.obs (N.fill B σ) ∧ ∀ s, N.ShowsExecuted s (N.fill B σ s) := by
  classical
  constructor
  · intro s s' x hs
    by_cases hx : N.IsExecuted s x
    · simp only [fill, hx, ite_true] at hs ⊢
      have := h s s' x hx <| h.history_eq s s' _ fun p hp hlt => hs p (by simpa [hp] using hlt)
      simp [this.1, this.2]
    · simp only [fill, hx, ite_false] at hs ⊢
      have hx' : ¬ N.IsExecuted s' x := fun hx' => hx <| (h s' s x hx' <|
        (h.history_eq s s' _ fun p hp _ => hs p (by simpa [hp] using hB s _ hp)).symm).1
      simp [hx']
  · intro s x hx
    refine ⟨fun p hp => ?_, fun y hy => by simpa [fill, hx, hy] using hB s x hx⟩
    simp only [fill, hx, ite_true]
    by_contra hge
    -- otherwise the other value of `p` changes nothing before `x`
    have hne : ∀ q, N.IsExecuted s (N.obs q) → σ s (N.obs q) < σ s x →
        Function.update s p (!s p) q = s q := fun q hq hlt => by
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact hge (by simpa [hq] using hlt)
    have := (h s _ x hx (h.history_eq s _ _ hne)).1
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hp
    have h1 := this p b hb
    have h2 := hx p b hb
    simp [h2] at h1

/-- If two scenarios agree on everything that is observed before `U` in one of them, they execute
the same time-points up to `U`, at the same times. -/
private theorem OnlyUsesPast.eq_of_le [LinearOrder K] [Finite V] {obs : P → V}
    {σ : (P → Bool) → V → K} (hσ : OnlyUsesPast obs σ) {s s' : P → Bool} {U : K}
    (hU : ∀ p, σ s (obs p) < U → s' p = s p) {x : V} (hx : σ s x ≤ U ∨ σ s' x ≤ U) :
    σ s' x = σ s x := by
  have := Fintype.ofFinite V
  rcases hx with hx | hx
  · exact hσ s s' x fun p hp => hU p (hp.trans_le hx)
  by_contra hne
  -- the first time-point at which the two differ
  obtain ⟨y, hy, hmin⟩ := (Finset.univ.filter fun y =>
    σ s' y ≤ U ∧ σ s' y ≠ σ s y).exists_min_image (σ s') ⟨x, by simp [hx, hne]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp] at hy hmin
  refine hy.2 (hσ s' s y fun p hp => ?_).symm
  have : σ s' (obs p) = σ s (obs p) := by
    by_contra h
    exact (hmin _ (hp.le.trans hy.1) h).not_gt hp
  exact (hU p (this ▸ hp.trans_le hy.1)).symm

/-- A monotone change of the times keeps a strategy dynamic, if an observation can be used at the
same time. The constraints do not matter. -/
theorem CSTN.IsDynamic.of_monotone {G H : Type*} [LinearOrder G] [LinearOrder H] {N₁ : CSTN V P G}
    {N₂ : CSTN V P H} (hN : Function.Injective N₁.obs) (hobs : N₂.obs = N₁.obs)
    {σ : CSTN.Strategy V P G} {τ : CSTN.Strategy V P H} (ho : τ.order = σ.order)
    (hle : ∀ s x s' y, σ.time s x ≤ σ.time s' y → τ.time s x ≤ τ.time s' y)
    (h : N₁.IsDynamic σ) : N₂.IsDynamic τ := by
  have hpos : N₂.pos τ = N₁.pos σ := by funext s x; simp only [CSTN.pos, hobs, ho]
  refine ⟨fun s => ho ▸ h.injective s, fun s _ _ hpq => ?_, fun s₁ s₂ x he => ?_⟩
  · rw [ho]
    rw [hobs] at hpq
    exact h.coherent s _ _ (lt_of_not_ge fun hge => (hle _ _ _ _ hge).not_gt hpq)
  · have := h.dynamic s₁ s₂ x <| h.history_eq hN fun p hp => by
      refine ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, ?_, ?_⟩).1.symm
      · rw [hobs]; exact hle _ _ _ _ hp.1
      · rw [ho, hpos]; exact hp.2
    rw [hpos]
    exact ⟨le_antisymm (hle _ _ _ _ this.1.le) (hle _ _ _ _ this.1.ge), this.2⟩

namespace ObservationGame

variable [Fintype V] [DecidableEq V] (obs : P → V) (F : (P → Bool) → (V → K) → Prop)

/-- The scenario `s` with the values of `o` for what `A` reveals. -/
@[expose] def reveal (A : Finset V) (s o : P → Bool) : P → Bool :=
  fun p => if obs p ∈ A then o p else s p

/-- The planner wins within some number of rounds from a position: the time-points in `D` have been
executed at the times `t`, the last of them at `T`, and they have revealed the values in `s`. The
values of `t` and `s` for everything else do not matter. Consecutive times are related by `R`, and
the goal is `F`. -/
@[expose] def Wins (R : K → K → Prop) : ℕ → Option K → Finset V → (V → K) → (P → Bool) → Prop
  | 0, _, D, t, s => D = Finset.univ ∧ F s t
  | r + 1, T, D, t, s => (D = Finset.univ ∧ F s t) ∨ ∃ U : K, (∀ T' ∈ T, R T' U) ∧
      ∃ A : Finset V, A.Nonempty ∧ Disjoint A D ∧
        ∀ o, Wins R r (some U) (D ∪ A) (fun x => if x ∈ A then U else t x) (reveal obs A s o)

variable {obs F}

/-- One more round does no harm. -/
theorem Wins.succ {R : K → K → Prop} {r : ℕ} {T : Option K} {D : Finset V} {t : V → K}
    {s : P → Bool} (h : Wins obs F R r T D t s) : Wins obs F R (r + 1) T D t s := by
  induction r generalizing T D t s with
  | zero => exact .inl h
  | succ r ih =>
    exact h.imp id fun ⟨U, hU, A, hA, hAD, h⟩ => ⟨U, hU, A, hA, hAD, fun o => ih (h o)⟩

section Strict

variable [LinearOrder K]

variable (obs F) in
/-- The strategy `σ` continues a position. All conditions are about the scenarios that agree with
what has been revealed. -/
private structure Continues (T : Option K) (D : Finset V) (t : V → K) (s₀ : P → Bool)
    (σ : (P → Bool) → V → K) : Prop where
  old : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x ∈ D, σ s x = t x
  new : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x ∉ D, ∀ T' ∈ T, T' < σ s x
  feas : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → F s (σ s)
  dyn : ∀ s s', (∀ p, obs p ∈ D → s p = s₀ p) → (∀ p, obs p ∈ D → s' p = s₀ p) →
    ∀ U, (∀ p, σ s (obs p) < U → s' p = s p) → ∀ x, σ s x ≤ U ∨ σ s' x ≤ U → σ s' x = σ s x

/-- From a winning position there is a strategy that continues it. -/
private theorem exists_continues {r : ℕ} {T : Option K} {D : Finset V} {t : V → K}
    {s₀ : P → Bool} (ht : ∀ x ∈ D, ∃ T' ∈ T, t x ≤ T')
    (h : Wins obs F (· < ·) r T D t s₀) : ∃ σ, Continues obs F T D t s₀ σ := by
  classical
  have done : ∀ {T t s₀}, F s₀ t → ∃ σ, Continues obs F T Finset.univ t s₀ σ := fun {T t s₀} hf =>
    ⟨fun _ => t, fun _ _ _ _ => rfl, fun _ _ x hx => absurd (Finset.mem_univ x) hx,
      fun s hs => (funext fun p => hs p (Finset.mem_univ _) : s = s₀) ▸ hf,
      fun _ _ _ _ _ _ _ _ => rfl⟩
  induction r generalizing T D t s₀ with
  | zero => obtain ⟨rfl, hf⟩ := h; exact done hf
  | succ r ih =>
    rcases h with ⟨rfl, hf⟩ | ⟨U, hU, A, -, hAD, h⟩
    · exact done hf
    have key : ∀ q : P → Bool, (∃ o, q = reveal obs A s₀ o) → ∃ σ, Continues obs F (some U) (D ∪ A)
        (fun x => if x ∈ A then U else t x) q σ := by
      rintro _ ⟨o, rfl⟩
      refine ih (fun x hx => ⟨U, rfl, ?_⟩) (h o)
      split_ifs with hxA
      · exact le_rfl
      · obtain ⟨T', hT', hle⟩ := ht x ((Finset.mem_union.mp hx).resolve_right hxA)
        exact hle.trans (hU T' hT').le
    have : Nonempty ((P → Bool) → V → K) := ⟨fun _ _ => U⟩
    choose! τ hτ using key
    have hag : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) →
        ∀ p, obs p ∈ D ∪ A → s p = reveal obs A s₀ s p := by
      intro s hs p hp
      unfold reveal
      split_ifs with hA
      · rfl
      · exact hs p ((Finset.mem_union.mp hp).resolve_right hA)
    have hG := fun s => hτ (reveal obs A s₀ s) ⟨s, rfl⟩
    -- before the next time, everything is known
    have hA : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x ∈ A, τ (reveal obs A s₀ s) s x = U :=
      fun s hs x hx => by
        rw [(hG s).old s (hag s hs) x (Finset.mem_union_right _ hx), ite_eq_left hx]
    have hD : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x ∈ D, τ (reveal obs A s₀ s) s x = t x :=
      fun s hs x hx => by
        rw [(hG s).old s (hag s hs) x (Finset.mem_union_left _ hx),
          ite_eq_right (Finset.disjoint_right.mp hAD hx)]
    have hN : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x ∉ D ∪ A, U < τ (reveal obs A s₀ s) s x :=
      fun s hs x hx => (hG s).new s (hag s hs) x hx U rfl
    refine ⟨fun s => τ (reveal obs A s₀ s) s, hD, fun s hs x hx T' hT' => ?_,
      fun s hs => (hG s).feas s (hag s hs), fun s s' hs hs' W hW x hx => ?_⟩
    · by_cases hxA : x ∈ A
      · exact (hU T' hT').trans_eq (hA s hs x hxA).symm
      · exact (hU T' hT').trans (hN s hs x (by simp [hx, hxA]))
    · by_cases hxD : x ∈ D
      · exact (hD s' hs' x hxD).trans (hD s hs x hxD).symm
      by_cases hxA : x ∈ A
      · exact (hA s' hs' x hxA).trans (hA s hs x hxA).symm
      have hUW : U < W := by
        have hx' : x ∉ D ∪ A := by simp [hxD, hxA]
        exact hx.elim (hN s hs x hx').trans_le (hN s' hs' x hx').trans_le
      have he : reveal obs A s₀ s' = reveal obs A s₀ s := by
        funext p
        unfold reveal
        split_ifs with hp
        · exact hW p ((hA s hs _ hp).trans_lt hUW)
        · rfl
      rw [he] at hx ⊢
      exact (hG s).dyn s s' (hag s hs) (he ▸ hag s' hs') W hW x hx

/-- A position is winning if a strategy continues it. The planner executes next what comes first in
any scenario. -/
private theorem wins_of_continues [Finite P] {r : ℕ} {T : Option K} {D : Finset V} {t : V → K}
    {s₀ : P → Bool}
    (hr : Dᶜ.card ≤ r)
    {σ : (P → Bool) → V → K} (h : Continues obs F T D t s₀ σ) : Wins obs F (· < ·) r T D t s₀ := by
  classical
  have := Fintype.ofFinite P
  have done : D = Finset.univ → F s₀ t := fun hD =>
    (funext fun x => h.old s₀ (fun _ _ => rfl) x (hD ▸ Finset.mem_univ x) : σ s₀ = t) ▸
      h.feas s₀ fun _ _ => rfl
  induction r generalizing T D t s₀ with
  | zero =>
    have hD : D = Finset.univ := by simpa using hr
    exact ⟨hD, done hD⟩
  | succ r ih =>
    by_cases hD : D = Finset.univ
    · exact .inl ⟨hD, done hD⟩
    right
    -- the first time after `T` at which something is executed, over all scenarios
    let S := (Finset.univ.filter fun q : (P → Bool) × V =>
      (∀ p, obs p ∈ D → q.1 p = s₀ p) ∧ q.2 ∉ D)
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by simpa [Finset.eq_univ_iff_forall] using hD
      exact ⟨(s₀, x), by simp [S, hx]⟩
    obtain ⟨⟨s₁, x₁⟩, hm, hmin⟩ := S.exists_min_image (fun q => σ q.1 q.2) hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, and_imp] at hm hmin
    set U := σ s₁ x₁
    -- up to `U`, all scenarios agree
    have hU : ∀ s, (∀ p, obs p ∈ D → s p = s₀ p) → ∀ x, σ s₁ x ≤ U ∨ σ s x ≤ U → σ s x = σ s₁ x :=
      fun s hs => h.dyn s₁ s hm.1 hs U fun p hp => by
        by_cases hpD : obs p ∈ D
        · exact (hs p hpD).trans (hm.1 p hpD).symm
        · exact absurd hp (hmin s₁ _ hm.1 hpD).not_gt
    let A := Finset.univ.filter fun x => x ∉ D ∧ σ s₁ x = U
    have hAm : ∀ x, x ∈ A ↔ x ∉ D ∧ σ s₁ x = U := fun x => by simp [A]
    have hAD : Disjoint A D := Finset.disjoint_left.mpr fun x hx => ((hAm x).mp hx).1
    refine ⟨U, h.new s₁ hm.1 x₁ hm.2, A, ⟨x₁, (hAm _).mpr ⟨hm.2, rfl⟩⟩, hAD, fun o => ?_⟩
    have hsub : ∀ {s : P → Bool}, (∀ p, obs p ∈ D ∪ A → s p = reveal obs A s₀ o p) →
        ∀ p, obs p ∈ D → s p = s₀ p := fun hs p hp => by
      rw [hs p (Finset.mem_union_left _ hp), reveal, ite_eq_right (Finset.disjoint_right.mp hAD hp)]
    have hG : Continues obs F (some U) (D ∪ A) (fun x => if x ∈ A then U else t x)
        (reveal obs A s₀ o) σ := by
      refine ⟨fun s hs x hx => ?_, fun s hs x hx T' hT' => ?_, fun s hs => h.feas s (hsub hs),
        fun s s' hs hs' => h.dyn s s' (hsub hs) (hsub hs')⟩
      · split_ifs with hxA
        · have := ((hAm x).mp hxA).2
          exact (hU s (hsub hs) x (.inl this.le)).trans this
        · exact h.old s (hsub hs) x ((Finset.mem_union.mp hx).resolve_right hxA)
      · obtain rfl : U = T' := Option.some.inj hT'
        simp only [Finset.mem_union, not_or] at hx
        refine lt_of_le_of_ne (hmin s x (hsub hs) hx.1) fun he => hx.2 ((hAm x).mpr ⟨hx.1, ?_⟩)
        exact (hU s (hsub hs) x (.inr he.ge)).symm.trans he.symm
    refine ih ?_ hG fun hD' => ?_
    · have : (D ∪ A)ᶜ.card < Dᶜ.card := Finset.card_lt_card <| by
        refine Finset.ssubset_iff_of_subset (Finset.compl_subset_compl.mpr Finset.subset_union_left)
          |>.mpr ⟨x₁, by simp [hm.2], by simp [hAm, hm.2, U]⟩
      omega
    · exact (funext fun x => hG.old _ (fun _ _ => rfl) x (hD' ▸ Finset.mem_univ x) :
        σ (reveal obs A s₀ o) = _) ▸ hG.feas _ fun _ _ => rfl

/-- A win gives a strategy. -/
private theorem Wins.exists_onlyUsesPast {r : ℕ} {t : V → K} {s₀ : P → Bool}
    (h : Wins obs F (· < ·) r none ∅ t s₀) :
    ∃ σ : (P → Bool) → V → K, (∀ s, F s (σ s)) ∧ OnlyUsesPast obs σ := by
  obtain ⟨σ, hσ⟩ := exists_continues (fun x hx => absurd hx (Finset.notMem_empty x)) h
  have he : ∀ s : P → Bool, ∀ p, obs p ∈ (∅ : Finset V) → s p = s₀ p :=
    fun _ _ h => absurd h (Finset.notMem_empty _)
  exact ⟨σ, fun s => hσ.feas s (he s), fun s s' x hs =>
    hσ.dyn s s' (he s) (he s') _ hs x (.inl le_rfl)⟩

/-- A strategy gives a win. -/
private theorem OnlyUsesPast.wins [Finite P] {σ : (P → Bool) → V → K} (hσ : OnlyUsesPast obs σ)
    (hF : ∀ s, F s (σ s)) {r : ℕ} (hr : Fintype.card V ≤ r) (t : V → K) (s₀ : P → Bool) :
    Wins obs F (· < ·) r none ∅ t s₀ :=
  wins_of_continues (σ := σ) (by simpa using hr)
    ⟨fun _ _ x hx => absurd hx (Finset.notMem_empty x), fun _ _ _ _ _ h => (nomatch h),
      fun s _ => hF s, fun _ _ _ _ _ hU _ hx => hσ.eq_of_le hU hx⟩

/-- **A win is a strategy**, if an observation can only be used later. The times `t` and the
scenario `s₀` do not matter, since nothing has been executed. -/
theorem wins_lt_iff [Finite P] {r : ℕ} (hr : Fintype.card V ≤ r) (t : V → K) (s₀ : P → Bool) :
    Wins obs F (· < ·) r none ∅ t s₀ ↔
      ∃ σ : (P → Bool) → V → K, (∀ s, F s (σ s)) ∧ OnlyUsesPast obs σ :=
  ⟨Wins.exists_onlyUsesPast, fun ⟨_, hF, hσ⟩ => OnlyUsesPast.wins hσ hF hr t s₀⟩

end Strict

/-! ### Rounds at the same time -/

/-- Other times. -/
private theorem Wins.map {K' : Type*} {R : K → K → Prop} {R' : K' → K' → Prop}
    {F' : (P → Bool) → (V → K') → Prop}
    (f : K → K') (hR : ∀ a b, R a b → R' (f a) (f b)) (hF : ∀ s t, F s t → F' s fun x => f (t x))
    {r : ℕ} {T : Option K} {D : Finset V} {t : V → K} {s : P → Bool} (h : Wins obs F R r T D t s) :
    Wins obs F' R' r (T.map f) D (fun x => f (t x)) s := by
  induction r generalizing T D t s with
  | zero => exact ⟨h.1, hF _ _ h.2⟩
  | succ r ih =>
    rcases h with h | ⟨U, hU, A, hA, hAD, h⟩
    · exact .inl ⟨h.1, hF _ _ h.2⟩
    · refine .inr ⟨f U, fun T' hT' => ?_, A, hA, hAD, fun o => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hT'
        exact hR _ _ (hU a ha)
      · have := ih (h o)
        simpa only [apply_ite f, Option.map_some] using this

/-- If rounds can be at the same time, the pairs of the time and the number of the round increase.
-/
private theorem Wins.lift [LinearOrder K] {r j : ℕ} {T : Option K} {D : Finset V}
    {t : V → K ×ₗ ℕ} {s : P → Bool}
    (h : Wins obs F (· ≤ ·) r T D (fun x => (ofLex (t x)).1) s) :
    Wins obs (fun s t => F s fun x => (ofLex (t x)).1) (· < ·) r
      (T.map fun a => toLex (a, j)) D t s := by
  induction r generalizing T D t s j with
  | zero => exact h
  | succ r ih =>
    rcases h with h | ⟨U, hU, A, hA, hAD, h⟩
    · exact .inl h
    · refine .inr ⟨toLex (U, j + 1), fun T' hT' => ?_, A, hA, hAD, fun o => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hT'
        exact Prod.Lex.toLex_lt_toLex.mpr <| (hU a ha).lt_or_eq.imp id fun h => ⟨h, j.lt_succ_self⟩
      · refine ih (T := some U) (j := j + 1) ?_
        simpa only [apply_ite (fun a : K ×ₗ ℕ => (ofLex a).1), ofLex_toLex] using h o

variable [LinearOrder K] [Finite P] {N : CSTN V P K}

/-- A strategy gives a win. -/
private theorem wins_of_isDynamic (hN : Function.Injective N.obs) {σ : CSTN.Strategy V P K}
    (hσ : N.IsDynamic σ) (hF : ∀ s, F s (σ.time s)) {r : ℕ} (hr : Fintype.card V ≤ r) (t : V → K)
    (s₀ : P → Bool) : Wins N.obs F (· ≤ ·) r none ∅ t s₀ := by
  -- the pairs of a time and a position only use the past
  let κ : (P → Bool) → V → K ×ₗ ℕ∞ := fun s x => toLex (σ.time s x, N.pos σ s x)
  refine Wins.map (fun a : K ×ₗ ℕ∞ => (ofLex a).1) (fun a b h => Prod.Lex.monotone_fst _ _ h.le)
    (fun _ _ h => h) (OnlyUsesPast.wins (F := fun s t => F s fun x => (ofLex (t x)).1) (σ := κ)
      (fun s s' x h => ?_) hF hr (fun x => toLex (t x, ⊤)) s₀)
  have := hσ.dynamic s s' x <| hσ.history_eq hN fun p hp => h p <|
    Prod.Lex.toLex_lt_toLex.mpr <| hp.1.lt_or_eq.imp id fun he =>
      ⟨he, (CSTN.pos_obs hN s p).trans_lt hp.2⟩
  exact congrArg toLex (Prod.ext this.1 this.2)

/-- A win gives a strategy. -/
private theorem Wins.exists_isDynamic {r : ℕ} {t : V → K} {s₀ : P → Bool}
    (h : Wins N.obs F (· ≤ ·) r none ∅ t s₀) :
    ∃ σ : CSTN.Strategy V P K, (∀ s, F s (σ.time s)) ∧ N.IsDynamic σ := by
  classical
  obtain ⟨τ, hF, hτ⟩ := (h.lift (j := 0) (t := fun x => toLex (t x, 0))).exists_onlyUsesPast
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have := Fintype.ofFinite P
  let κ : (P → Bool) → P → (K ×ₗ ℕ) ×ₗ Fin m := fun s p => toLex (τ s (N.obs p), e p)
  let ρ : (P → Bool) → P → ℕ := fun s p => (Finset.univ.filter fun q => κ s q < κ s p).card
  have hρ : ∀ s p q, κ s p < κ s q → ρ s p < ρ s q := fun s p q h => Finset.card_lt_card <|
    Finset.ssubset_iff_of_subset (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans h) |>.mpr ⟨p, by simp [h], by simp⟩
  let σ : CSTN.Strategy V P K := ⟨fun s x => (ofLex (τ s x)).1, ρ⟩
  refine ⟨σ, hF, fun s p q hpq => ?_,
    fun s p q hpq => ?_, fun s₁ s₂ x he => ?_⟩
  · have hκ : κ s p = κ s q := by
      rcases lt_trichotomy (κ s p) (κ s q) with h | h | h
      · exact absurd hpq (hρ s p q h).ne
      · exact h
      · exact absurd hpq (hρ s q p h).ne'
    exact e.injective (congrArg (fun a => (ofLex a).2) hκ)
  · refine hρ s p q (Prod.Lex.toLex_lt_toLex.mpr (.inl ?_))
    exact not_le.mp fun hle => (Prod.Lex.monotone_fst _ _ hle).not_gt hpq
  · -- everything that is observed before `x` is in the history
    have hag : ∀ p, τ s₁ (N.obs p) < τ s₁ x → s₂ p = s₁ p := fun p hp => by
      have hpos : (σ.order s₁ p : ℕ∞) < N.pos σ s₁ x :=
        (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mp <| le_iInf₂ fun q hq => by
          subst hq
          exact_mod_cast hρ s₁ p q (Prod.Lex.toLex_lt_toLex.mpr (.inl hp))
      exact ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, Prod.Lex.monotone_fst _ _ hp.le, hpos⟩).1.symm
    have key := fun y => hτ.eq_of_le hag (x := y)
    have hx := key x (.inl le_rfl)
    refine ⟨congrArg (fun a => (ofLex a).1) hx, iInf_congr fun q => iInf_congr fun hq => ?_⟩
    subst hq
    refine congrArg (Nat.cast : ℕ → ℕ∞) (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))
    have hq : κ s₂ q = κ s₁ q := congrArg (fun a => toLex (a, e q)) hx
    have hu : ∀ {s}, κ s u < κ s q → τ s (N.obs u) ≤ τ s (N.obs q) := fun h =>
      Prod.Lex.monotone_fst _ _ h.le
    constructor
    · intro h
      have := key (N.obs u) (.inr ((hu h).trans_eq hx))
      rwa [hq, show κ s₂ u = κ s₁ u from congrArg (fun a => toLex (a, e u)) this] at h
    · intro h
      have := key (N.obs u) (.inl (hu h))
      rwa [hq, show κ s₂ u = κ s₁ u from congrArg (fun a => toLex (a, e u)) this]

/-- **A win is a strategy**, if an observation can be used at the same time. The times `t` and the
scenario `s₀` do not matter, since nothing has been executed. -/
theorem wins_le_iff (hN : Function.Injective N.obs) {r : ℕ} (hr : Fintype.card V ≤ r) (t : V → K)
    (s₀ : P → Bool) : Wins N.obs F (· ≤ ·) r none ∅ t s₀ ↔
      ∃ σ : CSTN.Strategy V P K, (∀ s, F s (σ.time s)) ∧ N.IsDynamic σ :=
  ⟨fun h => h.exists_isDynamic, fun ⟨_, hF, hσ⟩ => wins_of_isDynamic hN hσ hF hr t s₀⟩

end ObservationGame

end Cslib.Algorithms.TemporalNetworks
