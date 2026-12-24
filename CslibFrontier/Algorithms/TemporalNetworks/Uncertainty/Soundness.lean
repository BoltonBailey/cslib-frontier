/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EdgeGeneration
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Order

/-!
# A semi-reducible negative loop rules out dynamic controllability

This is the first half of the fundamental theorem of simple temporal networks with uncertainty.
Every edge that the rules generate states a constraint that a viable dynamic strategy meets
(`Plays.holds_of_rule`), so a loop without lower-case edges has nonnegative length. The rules are
sound because the agent cannot tell apart two situations that differ only in links whose durations
it does not know (`Reveals.agree`). One proof covers both values of `Reaction` and causal
strategies, whose times also carry an order within an instant. If least durations are positive, it
only changes one duration at a time to the least or the greatest value. So it also covers strategies
for a restricted set of situations.

An upper-case edge `D → A` of length `w` for the link from `A` to `C` with bounds `x` and `y` is
usually read as a wait: `D` comes at least `-w` after `A`, or after `C`. It is read here as the
constraint `C ≤ D + w + y`, which implies the wait (`Plays.wait`) and passes through each rule by
one inequality.

## Main results

* `STNU.not_isDynamicallyControllable_of_hasSRNLoop`: a semi-reducible negative loop rules out
  dynamic controllability.
* `STNU.IsDynamic.le_of_generates`, `STNU.IsDynamic.wait_of_generates`: every viable dynamic
  strategy respects the generated ordinary edges and waits.
* `STNU.not_isDynamicallyControllableOn_of_hasSRNLoop`: such a loop also rules it out if the
  durations are known to form a situation in a nonempty extremal-closed set.
* `STNU.not_isDynamicallyControllableRevealing_of_hasSRNLoop`: such a loop also rules it out if the
  agent learns no duration before the least one has passed, but possibly before the link ends.
* `STNU.IsDynamicOn.revealing`: a dynamic strategy remains one if durations are revealed earlier.
* `STNU.not_isDynamicallyControllable_of_hasSRNLoop_of_dense`: for instantaneous reaction and
  densely ordered times, also when least durations may be `0`.
* `STNU.not_isCausallyControllable_of_hasSRNLoop`: it also rules out causal controllability.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 3, Theorems 3 and 4, for delayed reaction.
* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017], Definitions 2 and 3 and
  Lemmas 4 and 6, for extremal-closed sets of situations and durations that are revealed early.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G T : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
variable {N : STNU V K G} {Ω : Set (K → G)} {π : T →+ G} {dur : G → T} {rev : K → G → T}
variable {σ : (K → G) → V → T} {r r' : Reaction} [DecidableEq K]

/-- What `Reveals.agree` uses of a strategy. Its times are in `T`. A link `k` of duration `d` takes
`dur d` in `T`, and `d` is revealed `rev k d` after its activation. The agent sees what `r'` lets it
see, in the order of `T`. Only the situations in `Ω` are used. -/
private structure Reveals (N : STNU V K G) (Ω : Set (K → G)) (dur : G → T)
    (rev : K → G → T) (σ : (K → G) → V → T) (r' : Reaction) : Prop where
  rev_pos : ∀ {ω}, ω ∈ Ω → ∀ k, 0 < rev k (ω k)
  rev_le : ∀ {ω}, ω ∈ Ω → ∀ k, rev k (ω k) ≤ dur (ω k)
  follows : ∀ {ω}, ω ∈ Ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + dur (ω k)
  dynamic : ∀ {ω₁ ω₂}, ω₁ ∈ Ω → ω₂ ∈ Ω → ∀ {x}, ¬ N.IsContingent x →
    (∀ k, r'.Seen (σ ω₁ (N.act k) + rev k (ω₁ k)) (σ ω₁ x) ∨
        r'.Seen (σ ω₂ (N.act k) + rev k (ω₂ k)) (σ ω₁ x) →
      ω₁ k = ω₂ k ∧ σ ω₁ (N.act k) = σ ω₂ (N.act k)) → σ ω₁ x = σ ω₂ x

/-- What the soundness of the rules for `r` uses of a strategy. The requirements see its times
through `π`. In the situations in `Ω`, any duration can be replaced by the greatest one of its link,
and by others arbitrarily close to the least one that are revealed only at the end, and not later
than the duration that they replace. -/
private structure Plays (N : STNU V K G) (Ω : Set (K → G)) (π : T →+ G) (dur : G → T)
    (rev : K → G → T) (σ : (K → G) → V → T) (r r' : Reaction) : Prop
    extends N.Reveals Ω dur rev σ r' where
  isSituation : ∀ {ω}, ω ∈ Ω → N.IsSituation ω
  upper_mem : N.upper ∈ Ω
  update_upper : ∀ {ω}, ω ∈ Ω → ∀ k, Function.update ω k (N.upper k) ∈ Ω
  le_lower : ∀ {ω}, ω ∈ Ω → ∀ {k u},
    (∀ v, rev k v = dur v → dur v ≤ rev k (ω k) → Function.update ω k v ∈ Ω → u ≤ v) →
      u ≤ N.lower k
  mono : Monotone π
  le_rev : ∀ {ω}, ω ∈ Ω → ∀ k, N.lower k ≤ π (rev k (ω k))
  map_dur : ∀ d, π (dur d) = d
  not_seen : ∀ {s t : T} {w : G}, r.Guard w → π t ≤ π s + w → ¬ r'.Seen s t
  meets : ∀ {ω}, ω ∈ Ω → ∀ i j, (π (σ ω j) : WithTop G) ≤ π (σ ω i) + N.req i j

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private theorem Reaction.Seen.of_lt {s t : T} (h : s < t) : r.Seen s t := by
  cases r <;> simp [Seen, h, h.le]

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private theorem Reaction.Seen.le {s t : T} (h : r.Seen s t) : s ≤ t := by
  cases r <;> simp only [Seen] at h <;> order

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private theorem Reaction.Seen.mono {s s' t t' : T} (h : r.Seen s t) (hs : s' ≤ s) (ht : t ≤ t') :
    r.Seen s' t' := by
  cases r <;> simp only [Seen] at h ⊢ <;> order

private theorem Reaction.Guard.not_seen {s t w : G} (hw : r.Guard w) (h : t ≤ s + w) :
    ¬ r.Seen s t := by
  cases r <;> simp only [Guard, Seen, not_lt, not_le] at hw ⊢ <;> grind

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [AddCommGroup T]
  [IsOrderedAddMonoid T] [DecidableEq K] in
/-- Two situations are known alike at `t` if the links whose durations are known in either agree. -/
private theorem setOf_seen_eq {ω₁ ω₂ : K → G} {s₁ s₂ : K → T} {t : T}
    (h : ∀ k, r.Seen (s₁ k) t ∨ r.Seen (s₂ k) t → ω₁ k = ω₂ k ∧ s₁ k = s₂ k) :
    {p : K × G | r.Seen (s₁ p.1) t ∧ ω₁ p.1 = p.2} =
      {p | r.Seen (s₂ p.1) t ∧ ω₂ p.1 = p.2} := by
  ext ⟨j, d⟩
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨c, e⟩ := h j (.inl a)
    exact ⟨e ▸ a, c ▸ b⟩
  · rintro ⟨a, b⟩
    obtain ⟨c, e⟩ := h j (.inr a)
    exact ⟨e ▸ a, c ▸ b⟩

omit [IsOrderedAddMonoid G] [DecidableEq K] in
/-- Durations are observed at the end of a link: this is the case `ρ k d = d`. -/
private theorem IsDynamicOn.isDynamicRevealing {σ : (K → G) → V → G} (hd : N.IsDynamicOn Ω σ r) :
    N.IsDynamicRevealing (fun _ => id) Ω σ r := by
  have e : ∀ s t, N.revealedHistory (fun _ => id) s t r = N.history s t r := fun s t => by
    ext ⟨k, d⟩
    exact and_congr_left fun h => by
      simp [show s (N.tgt k) = s (N.act k) + d from (add_eq_of_eq_sub' h.symm).symm]
  intro ω₁ h₁ ω₂ h₂ x hx h
  exact hd ω₁ h₁ ω₂ h₂ x hx (by rwa [e, e] at h)

omit [DecidableEq K] in
/-- A dynamic strategy for durations that are revealed at the times `ρ`, or at earlier times
`rev`. -/
private theorem IsDynamicRevealing.reveals {σ : (K → G) → V → G} {ρ rev : K → G → G}
    (hd : N.IsDynamicRevealing ρ Ω σ r)
    (hf : ∀ ω ∈ Ω, ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k)
    (hr : ∀ ω ∈ Ω, ∀ k, 0 < rev k (ω k) ∧ rev k (ω k) ≤ ω k ∧ rev k (ω k) ≤ ρ k (ω k)) :
    N.Reveals Ω id rev σ r where
  rev_pos {ω} h k := (hr ω h k).1
  rev_le {ω} h k := (hr ω h k).2.1
  follows {ω} h := hf ω h
  dynamic {ω₁ ω₂} h₁ h₂ x hx h := hd ω₁ h₁ ω₂ h₂ x hx <| by
    have e : ∀ {ω}, ω ∈ Ω → N.revealedHistory ρ (σ ω) (σ ω₁ x) r =
        {p | r.Seen (σ ω (N.act p.1) + ρ p.1 (ω p.1)) (σ ω₁ x) ∧ ω p.1 = p.2} := fun {ω} h => by
      ext ⟨k, d⟩
      simp only [revealedHistory, Set.mem_ofPred_eq, hf ω h, add_sub_cancel_left]
      exact and_congr_left fun h => by rw [← h]
    rw [e h₁, e h₂]
    exact setOf_seen_eq (s₁ := fun k => σ ω₁ (N.act k) + ρ k (ω₁ k))
      (s₂ := fun k => σ ω₂ (N.act k) + ρ k (ω₂ k)) fun k hk =>
        have hk := h k (hk.imp (.mono · (add_le_add_right (hr ω₁ h₁ k).2.2 _) le_rfl)
          (.mono · (add_le_add_right (hr ω₂ h₂ k).2.2 _) le_rfl))
        hk.imp_right fun e => by rw [e, hk.1]

/-- A strategy that is viable and dynamic on `Ω`. -/
private theorem IsDynamicOn.plays {σ : (K → G) → V → G} (hd : N.IsDynamicOn Ω σ r)
    (hv : N.IsViableOn Ω σ) (hΩ : ∀ {ω}, ω ∈ Ω → N.IsSituation ω) (hu : N.upper ∈ Ω)
    (hu' : ∀ {ω}, ω ∈ Ω → ∀ k, Function.update ω k (N.upper k) ∈ Ω)
    (hl : ∀ {ω}, ω ∈ Ω → ∀ {k u},
      (∀ v ≤ ω k, Function.update ω k v ∈ Ω → u ≤ v) → u ≤ N.lower k)
    (hpos : ∀ {ω}, ω ∈ Ω → ∀ k, 0 < ω k) : N.Plays Ω (.id G) id (fun _ => id) σ r r where
  toReveals := hd.isDynamicRevealing.reveals hv.follows fun _ h k => ⟨hpos h k, le_rfl, le_rfl⟩
  isSituation := hΩ
  upper_mem := hu
  update_upper := hu'
  le_lower h _ _ hv := hl h fun v hle => hv v rfl hle
  mono := monotone_id
  le_rev h k := (hΩ h k).1
  map_dur _ := rfl
  not_seen := Reaction.Guard.not_seen
  meets {ω} h := hv.meets ω h

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- An extremal-closed set that is not empty has the situation with all greatest durations. -/
private theorem IsExtremalClosed.upper_mem [Finite K]
    (h : N.IsExtremalClosed Ω) (hne : Ω.Nonempty) : N.upper ∈ Ω := by
  have := Fintype.ofFinite K
  obtain ⟨ω, hω⟩ := hne
  suffices H : ∀ s : Finset K, s.piecewise N.upper ω ∈ Ω by simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hω
  | insert k s _ ih => simpa [Finset.piecewise_insert] using h.update_upper _ ih k

/-- A viable strategy for durations that are revealed at the times `ρ`. The times `rev` are not
later, and between the least duration and the end. -/
private theorem IsDynamicRevealing.plays [Finite V] {σ : (K → G) → V → G} {ρ rev : K → G → G}
    (hd : N.IsDynamicRevealing ρ Ω σ r) (hN : N.WellFormed) (hv : N.IsViableOn Ω σ)
    (hΩ : N.IsExtremalClosed Ω) (hne : Ω.Nonempty)
    (hr : ∀ ω ∈ Ω, ∀ k, N.lower k ≤ rev k (ω k) ∧ rev k (ω k) ≤ ω k ∧ rev k (ω k) ≤ ρ k (ω k)) :
    N.Plays Ω (.id G) id rev σ r r where
  toReveals := hd.reveals hv.follows fun ω h k =>
    ⟨(hN.lower_pos k).trans_le (hr ω h k).1, (hr ω h k).2⟩
  isSituation := hΩ.isSituation _
  upper_mem := have := Finite.of_injective N.tgt hN.tgt_injective; hΩ.upper_mem hne
  update_upper := hΩ.update_upper _
  le_lower {ω} h {k u} hu := by
    have hm := hΩ.update_lower ω h k
    have hl := hr _ hm k
    rw [Function.update_self] at hl
    exact hu _ (le_antisymm hl.2.1 hl.1) (hr ω h k).1 hm
  mono := monotone_id
  le_rev {ω} h k := (hr ω h k).1
  map_dur _ := rfl
  not_seen := Reaction.Guard.not_seen
  meets {ω} h := hv.meets ω h

private theorem IsDynamic.plays_of_wellFormed [Finite V] {σ : (K → G) → V → G}
    (hd : N.IsDynamic σ r) (hN : N.WellFormed) (hv : N.IsViable σ) :
    N.Plays {ω | N.IsSituation ω} (.id G) id (fun _ => id) σ r r := by
  classical
  have hd' : N.IsDynamicOn {ω | N.IsSituation ω} σ r := fun ω₁ h₁ ω₂ h₂ => hd ω₁ ω₂ h₁ h₂
  exact hd'.isDynamicRevealing.plays hN ⟨hv.follows, hv.meets⟩ isExtremalClosed_setOf_isSituation
    ⟨N.upper, fun k => ⟨hN.lower_le_upper k, le_rfl⟩⟩ fun _ h k =>
      ⟨(h k).1, le_rfl, le_rfl⟩

private theorem IsCausal.plays {σ : (K → G) → V → G ×ₗ ℤ} (hσ : N.IsCausal σ)
    (hl : ∀ k, 0 ≤ N.lower k) (hu : ∀ k, N.lower k ≤ N.upper k) :
    N.Plays {ω | N.IsSituation ω} (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G) rankedDuration
      (fun _ => rankedDuration) σ .instantaneous .delayed where
  isSituation h := h
  upper_mem k := ⟨hu k, le_rfl⟩
  update_upper := isExtremalClosed_setOf_isSituation.update_upper _
  le_lower {ω} h {k _} hv :=
    hv _ rfl (rankedDuration_mono (h k).1) (isExtremalClosed_setOf_isSituation.update_lower ω h k)
  mono := Prod.Lex.monotone_fst
  rev_pos h k := rankedDuration_pos ((hl k).trans (h k).1)
  rev_le _ _ := le_rfl
  le_rev h k := (h k).1
  map_dur _ := rfl
  not_seen {s t w} hw h hs := by
    have := Prod.Lex.monotone_fst _ _ (le_of_lt hs)
    simp only [Reaction.Guard] at hw
    have h : (ofLex t).1 ≤ (ofLex s).1 + w := h
    grind
  follows {ω} h := hσ.follows ω h
  meets {ω} h := hσ.meets ω h
  dynamic {ω₁ ω₂} h₁ h₂ x hx h := hσ.dynamic ω₁ ω₂ h₁ h₂ x hx <| setOf_seen_eq (r := .delayed)
      (s₁ := fun k => σ ω₁ (N.tgt k)) (s₂ := fun k => σ ω₂ (N.tgt k)) fun k hk => by
    rw [hσ.follows ω₁ h₁, hσ.follows ω₂ h₂] at hk ⊢
    exact (h k hk).imp_right fun e => by rw [e, (h k hk).1]

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem Reveals.lt_tgt (hp : N.Reveals Ω dur rev σ r') {ω : K → G} (h : ω ∈ Ω)
    (k : K) : σ ω (N.act k) < σ ω (N.tgt k) := by
  rw [hp.follows h]; exact lt_add_of_pos_right _ ((hp.rev_pos h k).trans_le (hp.rev_le h k))

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem Reveals.lt_rev (hp : N.Reveals Ω dur rev σ r') {ω : K → G} (h : ω ∈ Ω)
    (k : K) : σ ω (N.act k) < σ ω (N.act k) + rev k (ω k) :=
  lt_add_of_pos_right _ (hp.rev_pos h k)

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem Reveals.rev_le_tgt (hp : N.Reveals Ω dur rev σ r') {ω : K → G} (h : ω ∈ Ω)
    (k : K) : σ ω (N.act k) + rev k (ω k) ≤ σ ω (N.tgt k) := by
  rw [hp.follows h]; exact add_le_add_right (hp.rev_le h k) _

omit [IsOrderedAddMonoid G] [IsOrderedAddMonoid T] in
/-- The end of a link, as the requirements see it. -/
private theorem Plays.map_tgt (hp : N.Plays Ω π dur rev σ r r') {ω : K → G} (h : ω ∈ Ω)
    (k : K) : π (σ ω (N.tgt k)) = π (σ ω (N.act k)) + ω k := by
  rw [hp.follows h, map_add, hp.map_dur]

omit [AddCommGroup G] [IsOrderedAddMonoid G] [DecidableEq K] in
/-- **Agreement.** If the duration of no link on which two situations differ is known at `t`, a
time-point executed by `t` in one of them, other than the end of such a link, is executed at the
same time in both. -/
private theorem Reveals.agree [Finite V] (hp : N.Reveals Ω dur rev σ r') {ω₁ ω₂ : K → G}
    (h₁ : ω₁ ∈ Ω) (h₂ : ω₂ ∈ Ω) {t : T}
    (hdiff : ∀ j, ω₁ j ≠ ω₂ j →
      ¬ r'.Seen (σ ω₁ (N.act j) + rev j (ω₁ j)) t ∧
        ¬ r'.Seen (σ ω₂ (N.act j) + rev j (ω₂ j)) t)
    {x : V} (hx : min (σ ω₁ x) (σ ω₂ x) ≤ t) (hx' : ∀ j, N.tgt j = x → ω₁ j = ω₂ j) :
    σ ω₁ x = σ ω₂ x := by
  classical
  have := Fintype.ofFinite V
  by_contra hne
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun y => (min (σ ω₁ y) (σ ω₂ y) ≤ t ∧ ∀ j, N.tgt j = y → ω₁ j = ω₂ j) ∧
      σ ω₁ y ≠ σ ω₂ y)
    (fun y => min (σ ω₁ y) (σ ω₂ y)) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx, hx'⟩, hne⟩⟩
  obtain ⟨-, ⟨hzt, hzj⟩, hzne⟩ := Finset.mem_filter.mp hz
  -- everything strictly before `z` agrees
  have hbefore : ∀ y, min (σ ω₁ y) (σ ω₂ y) < min (σ ω₁ z) (σ ω₂ z) → σ ω₁ y = σ ω₂ y := by
    intro y hy
    by_contra hyne
    refine absurd (hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hy.trans_le hzt).le,
      fun j hj => ?_⟩, hyne⟩)) hy.not_ge
    by_contra hjne
    obtain ⟨a1, a2⟩ := hdiff j hjne
    subst hj
    rcases min_lt_iff.mp (hy.trans_le hzt) with h | h
    · exact a1 (.of_lt ((hp.rev_le_tgt h₁ j).trans_lt h))
    · exact a2 (.of_lt ((hp.rev_le_tgt h₂ j).trans_lt h))
  by_cases hc : N.IsContingent z
  · obtain ⟨j, rfl⟩ := hc
    have hA := hbefore (N.act j) (min_lt_min (hp.lt_tgt h₁ j) (hp.lt_tgt h₂ j))
    exact hzne (by rw [hp.follows h₁, hp.follows h₂, hA, hzj j rfl])
  · have key : ∀ j, r'.Seen (σ ω₁ (N.act j) + rev j (ω₁ j)) (min (σ ω₁ z) (σ ω₂ z)) ∨
        r'.Seen (σ ω₂ (N.act j) + rev j (ω₂ j)) (min (σ ω₁ z) (σ ω₂ z)) → ω₁ j = ω₂ j ∧
          σ ω₁ (N.act j) = σ ω₂ (N.act j) := by
      intro j hj
      have hj' : ω₁ j = ω₂ j := by
        by_contra hjne
        obtain ⟨a1, a2⟩ := hdiff j hjne
        rcases hj with hj | hj
        · exact a1 (hj.mono le_rfl hzt)
        · exact a2 (hj.mono le_rfl hzt)
      refine ⟨hj', hbefore _ (min_lt_iff.mpr ?_)⟩
      rcases hj with hj | hj
      · exact .inl ((hp.lt_rev h₁ j).trans_le hj.le)
      · exact .inr ((hp.lt_rev h₂ j).trans_le hj.le)
    rcases min_choice (σ ω₁ z) (σ ω₂ z) with hm | hm
    · rw [hm] at key
      exact hzne (hp.dynamic h₁ h₂ hc key)
    · rw [hm] at key
      exact hzne (hp.dynamic h₂ h₁ hc fun k hk => (key k hk.symm).imp .symm .symm).symm

omit [IsOrderedAddMonoid G] in
/-- Changing the duration of one link does not move its activation. -/
private theorem Plays.act_update [Finite V] (hp : N.Plays Ω π dur rev σ r r')
    {ω : K → G} (h : ω ∈ Ω) (k : K) {v : G} (h' : Function.update ω k v ∈ Ω) :
    σ (Function.update ω k v) (N.act k) = σ ω (N.act k) := by
  refine (hp.agree h h' (t := min (σ ω (N.act k)) (σ (Function.update ω k v) (N.act k)))
    ?_ le_rfl ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    exact ⟨fun hs => ((hp.lt_rev h j).trans_le (hs.le.trans (min_le_left _ _))).false,
      fun hs => ((hp.lt_rev h' j).trans_le (hs.le.trans (min_le_right _ _))).false⟩
  · intro j hj
    have hjk : j ≠ k := by
      rintro rfl
      exact (hp.lt_tgt h j).ne (congrArg _ hj.symm)
    exact (Function.update_of_ne hjk _ _).symm

omit [IsOrderedAddMonoid G] in
/-- A time-point executed before the duration of a link is known does not move when only that
duration changes. -/
private theorem Plays.agree_update [Finite V] (hp : N.Plays Ω π dur rev σ r r')
    {ω : K → G} (h : ω ∈ Ω) (k : K) {v : G} (h' : Function.update ω k v ∈ Ω)
    {t : T} (ht : ¬ r'.Seen (σ ω (N.act k) + rev k (ω k)) t)
    (ht' : ¬ r'.Seen (σ ω (N.act k) + rev k v) t)
    {x : V} (hx : min (σ ω x) (σ (Function.update ω k v) x) ≤ t) (hne : N.tgt k ≠ x) :
    σ (Function.update ω k v) x = σ ω x := by
  refine (hp.agree h h' ?_ hx ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    refine ⟨ht, ?_⟩
    rw [hp.act_update h j h', Function.update_self]
    exact ht'
  · rintro j rfl
    exact (Function.update_of_ne (fun e => hne (congrArg N.tgt e.symm)) _ _).symm

omit [IsOrderedAddMonoid G] in
/-- The same when the duration becomes shorter: it is enough that the earlier end is not known,
if the new duration is revealed at the end, and not later than the old one. -/
private theorem Plays.agree_shorten [Finite V] (hp : N.Plays Ω π dur rev σ r r')
    {ω : K → G} (h : ω ∈ Ω) (k : K) {v : G} (h' : Function.update ω k v ∈ Ω)
    (hv : rev k v = dur v) (hle : dur v ≤ rev k (ω k)) {x : V}
    (hs : ¬ r'.Seen (σ ω (N.act k) + dur v) (σ (Function.update ω k v) x)) (hne : N.tgt k ≠ x) :
    σ (Function.update ω k v) x = σ ω x :=
  hp.agree_update h k h'
    (fun h' => hs (h'.mono (add_le_add_right hle _) le_rfl)) (hv ▸ hs) (min_le_right _ _) hne

/-- **The wait.** If the end of a link is always within `u` of `d`, then `d` waits for
`upper - u` after the activation, or until the duration of the link could be known: that is when it
is revealed or when the greatest one would be, whichever is earlier. -/
private theorem Plays.wait [Finite V] (hp : N.Plays Ω π dur rev σ r r') (k : K) {d : V} {u : G}
    (hord : ∀ ω ∈ Ω, π (σ ω (N.tgt k)) ≤ π (σ ω d) + u)
    {ω : K → G} (h : ω ∈ Ω) :
    π (σ ω (N.act k)) ≤ π (σ ω d) + u - N.upper k ∨
      σ ω (N.act k) + min (rev k (ω k)) (rev k (N.upper k)) ≤ σ ω d := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfar, hlt⟩ := hcon
  have h' := hp.update_upper h k
  have hd : σ (Function.update ω k (N.upper k)) d = σ ω d :=
    hp.agree_update h k h' (t := σ ω d)
      (fun hs => (hs.le.trans_lt hlt).not_ge (add_le_add_right (min_le_left _ _) _))
      (fun hs => (hs.le.trans_lt hlt).not_ge (add_le_add_right (min_le_right _ _) _))
      (min_le_left _ _) (fun hc => ((hc ▸ hlt).trans_le
        ((add_le_add_right (min_le_left _ _) _).trans (hp.rev_le_tgt h k))).false)
  have := hord _ h'
  rw [hp.map_tgt h' k, hp.act_update h k h', Function.update_self, hd] at this
  grind

/-- What an edge says of a strategy. An upper-case edge `d → A` of length `w` for the link from
`A` to `C` with upper bound `y` is read as `C ≤ d + w + y`; the wait follows by `Plays.wait`. -/
private def Holds (N : STNU V K G) (Ω : Set (K → G)) (π : T →+ G) (σ : (K → G) → V → T)
    (e : Edge V K G) : Prop :=
  match e.label with
  | .ordinary => ∀ ω ∈ Ω, π (σ ω e.dst) ≤ π (σ ω e.src) + e.weight
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = N.lower k
  | .upper k => e.dst = N.act k ∧ ∀ ω ∈ Ω,
      π (σ ω (N.tgt k)) ≤ π (σ ω e.src) + e.weight + N.upper k

omit [IsOrderedAddMonoid G] [IsOrderedAddMonoid T] in
private theorem Plays.holds_of_hasEdge (hp : N.Plays Ω π dur rev σ r r') {e : Edge V K G}
    (h : N.HasEdge e) : N.Holds Ω π σ e := by
  cases h with
  | @requirement i j w h =>
    intro ω hω
    have := hp.meets hω i j
    rw [h] at this
    exact_mod_cast this
  | lower k => exact ⟨rfl, rfl, rfl⟩
  | upper k => exact ⟨rfl, fun ω _ => by simp⟩

/-- **Every rule is sound.** -/
private theorem Plays.holds_of_rule [Finite V] (hp : N.Plays Ω π dur rev σ r r')
    {es : List (Edge V K G)} {e : Edge V K G} (h : N.Rule r es e)
    (hes : ∀ e ∈ es, N.Holds Ω π σ e) : N.Holds Ω π σ e := by
  classical
  cases h with
  | noCase d e f v w =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨h1, h2⟩ := hes
    intro ω hω
    have := h1 ω hω
    have := h2 ω hω
    simp only at *
    grind
  | upperCase d e f v w k _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨h1, hf, h2⟩ := hes
    refine ⟨hf, fun ω hω => ?_⟩
    have := h1 ω hω
    have := h2 ω hω
    simp only at *
    grind
  | lowerCase a c f v w k hw hf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨⟨ha, hc, hx⟩, h2⟩ := hes
    simp only at ha hc hx
    subst ha hc hx
    intro ω h
    suffices hs : π (σ ω f) - π (σ ω (N.act k)) - w ≤ N.lower k by simp only; grind
    refine hp.le_lower h fun u hr hu' h' => ?_
    have := h2 _ h'
    simp only at this ⊢
    have hs := hp.not_seen hw this
    rw [hp.follows h' k, hp.act_update h k h', Function.update_self] at hs
    rw [hp.map_tgt h' k, hp.act_update h k h', Function.update_self] at this
    have hne : N.tgt k ≠ f := by
      rintro rfl
      cases r with
      | delayed => exact hf rfl rfl
      | instantaneous =>
        have := h2 _ h'
        simp only [Reaction.Guard] at this hw
        grind
    rw [hp.agree_shorten h k h' hr hu' hs hne] at this
    grind
  | crossCase a c f v w k j hw hj hf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨⟨ha, hc, hx⟩, hg, h2⟩ := hes
    simp only at ha hc hx hg
    subst ha hc hx hg
    refine ⟨rfl, fun ω h => ?_⟩
    have hjk : j ≠ k := fun e => hj (e ▸ rfl)
    suffices hs : π (σ ω (N.tgt j)) - π (σ ω (N.act k)) - w - N.upper j ≤ N.lower k by
      simp only; grind
    refine hp.le_lower h fun u hr hu' h' => ?_
    have hC := hp.follows h' k
    rw [hp.act_update h k h', Function.update_self] at hC
    have e := hp.map_tgt h j
    have e' := hp.map_tgt h' j
    rw [Function.update_of_ne hjk] at e'
    have hwait := hp.wait j (d := N.tgt k) (u := w + N.upper j)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h'
    have hlt : σ (Function.update ω k u) (N.act j) < σ (Function.update ω k u) (N.act j) +
        min (rev j (Function.update ω k u j)) (rev j (N.upper j)) :=
      lt_add_of_pos_right _ (lt_min (hp.rev_pos h' j) (hp.rev_pos hp.upper_mem j))
    have hA : σ (Function.update ω k u) (N.act j) = σ ω (N.act j) := by
      have hs : ¬ r'.Seen (σ ω (N.act k) + dur u)
          (σ (Function.update ω k u) (N.act j)) := by
        rw [← hC]
        rcases hwait with hwait | hwait
        · exact hp.not_seen hw (by grind)
        · exact fun hs => (hlt.trans_le (hwait.trans hs.le)).false
      refine hp.agree_shorten h k h' hr hu' hs fun hc => ?_
      cases r with
      | delayed => exact hf rfl hc
      | instantaneous =>
        rw [hc] at hwait
        simp only [Reaction.Guard] at hw
        rcases hwait with hwait | hwait
        · grind
        · exact (hlt.trans_le hwait).false
    have := h2 _ h'
    simp only at this ⊢
    rw [hp.map_tgt h' k, hp.act_update h k h', Function.update_self] at this
    grind
  | labelRemoval d a z k hz =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hes
    obtain ⟨ha, h2⟩ := hes
    simp only at ha
    subst ha
    intro ω h
    have := le_min (hp.le_rev h k) (hp.le_rev hp.upper_mem k)
    rw [← hp.mono.map_min] at this
    simp only
    rcases hp.wait k (d := d) (u := z + N.upper k)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h with hw | hw
    · grind
    · have := hp.mono hw
      rw [map_add] at this
      grind

omit [IsOrderedAddMonoid T] in
/-- A path all of whose edges hold, none of them lower-case, bounds the schedule in which every
link takes its greatest duration. -/
private theorem Plays.le_of_isWalk (hp : N.Plays Ω π dur rev σ r r') {v : V} :
    ∀ {es : List (Edge V K G)} {u : V},
    (edgeGraph V K G).IsWalk (fun e => N.Holds Ω π σ e ∧ ∀ k, e.label ≠ .lower k) u v es →
      π (σ N.upper v) ≤ π (σ N.upper u) + (edgeGraph V K G).walkWeight es
  | [], u, h => by
    obtain rfl : u = v := h
    simp
  | ⟨s, l, w, d⟩ :: es, u, ⟨hs, ⟨he, hl⟩, h⟩ => by
    have hω := hp.upper_mem
    have ih := hp.le_of_isWalk h
    obtain rfl : s = u := hs
    have hd : π (σ N.upper d) ≤ π (σ N.upper s) + w := by
      cases l with
      | ordinary => exact he _ hω
      | lower k => exact absurd rfl (hl k)
      | upper k =>
        obtain ⟨hd, hk⟩ := he
        simp only at hd
        subst hd
        have := hk _ hω
        rw [hp.map_tgt hω k] at this
        simpa using this
    rw [ArcGraph.walkWeight_cons]
    simp only [edgeGraph] at ih ⊢
    grind

private theorem Plays.not_hasSRNLoop [Finite V] (hp : N.Plays Ω π dur rev σ r r') :
    ¬ N.HasSRNLoop r := by
  rintro ⟨u, es, hw, ⟨es', hes', hl⟩, hneg⟩
  have key := isWalk_of_reflTransGen_transforms hp.holds_of_rule hes'
    (hw.mono fun e he => hp.holds_of_hasEdge (hw.mem e he))
  have := hp.le_of_isWalk (key.1.mono fun e he => ⟨key.2.2 e he, hl e he⟩)
  rw [key.2.1] at this
  exact absurd this (not_le.mpr (add_lt_of_neg_right _ hneg))

omit [DecidableEq K] in
/-- **Generated ordinary edges are sound**: every viable dynamic strategy meets them. -/
theorem IsDynamic.le_of_generates [Finite V] {σ : (K → G) → V → G} (hd : N.IsDynamic σ r)
    (hN : N.WellFormed) (hv : N.IsViable σ) {u v : V} {w : G} (h : N.Generates r none u v w)
    {ω : K → G} (hω : N.IsSituation ω) : σ ω v ≤ σ ω u + w := by
  classical
  have hp := hd.plays_of_wellFormed hN hv
  exact h.of_rules (fun _ => hp.holds_of_hasEdge) hp.holds_of_rule ω hω

omit [DecidableEq K] in
/-- **Generated upper-case edges are waits**: in every viable dynamic strategy, an upper-case edge
of length `w` from `d` makes `d` come at least `-w` after the activation of the link, or not before
the link ends. -/
theorem IsDynamic.wait_of_generates [Finite V] {σ : (K → G) → V → G} (hd : N.IsDynamic σ r)
    (hN : N.WellFormed) (hv : N.IsViable σ) {k : K} {d a : V} {w : G}
    (h : N.Generates r (some k) d a w) {ω : K → G} (hω : N.IsSituation ω) :
    σ ω (N.act k) ≤ σ ω d + w ∨ σ ω (N.tgt k) ≤ σ ω d := by
  classical
  have hp := hd.plays_of_wellFormed hN hv
  obtain ⟨-, h⟩ := h.of_rules (fun _ => hp.holds_of_hasEdge) hp.holds_of_rule
  have := hp.wait k (d := d) (u := w + N.upper k) (fun ω hω => by
    have := h ω hω
    rwa [add_assoc] at this) hω
  refine this.imp (fun h => h.trans_eq (by simp [← add_assoc])) fun h => ?_
  rwa [min_eq_left (show id (ω k) ≤ id (N.upper k) from (hω k).2), id, ← hv.follows ω hω] at h

omit [DecidableEq K] in
/-- **A semi-reducible negative loop rules out dynamic controllability**
([Hunsberger2016][Hunsberger2016], Theorem 4, for delayed reaction). -/
theorem not_isDynamicallyControllable_of_hasSRNLoop [Finite V] (hN : N.WellFormed)
    (h : N.HasSRNLoop r) : ¬ N.IsDynamicallyControllable r := by
  classical
  exact fun ⟨_, hv, hd⟩ => (hd.plays_of_wellFormed hN hv).not_hasSRNLoop h

/-- **A semi-reducible negative loop rules out dynamic controllability** also if the durations are
known to form a situation in a set that is extremal-closed and not empty. Lemma 6 of
[CairoRizzi2017][CairoRizzi2017] is the corresponding statement for the rules used there. -/
theorem not_isDynamicallyControllableOn_of_hasSRNLoop [Finite V]
    (hN : N.WellFormed) (hΩ : N.IsExtremalClosed Ω) (hne : Ω.Nonempty) (h : N.HasSRNLoop r) :
    ¬ N.IsDynamicallyControllableOn Ω r :=
  fun ⟨_, hv, hd⟩ => (hd.isDynamicRevealing.plays hN hv hΩ hne fun ω h k =>
    ⟨(hΩ.isSituation ω h k).1, le_rfl, le_rfl⟩).not_hasSRNLoop h

/-- **A semi-reducible negative loop rules out dynamic controllability** also if each duration is
revealed only at the time `ρ k d` after the activation of its link, if this is not before the least
duration has passed. For `ρ k d = N.lower k` this is the setting of
[CairoRizzi2017][CairoRizzi2017], Definition 3 and Lemma 6. -/
theorem not_isDynamicallyControllableRevealing_of_hasSRNLoop [Finite V] {ρ : K → G → G}
    (hN : N.WellFormed) (hΩ : N.IsExtremalClosed Ω) (hne : Ω.Nonempty)
    (hρ : ∀ ω ∈ Ω, ∀ k, N.lower k ≤ ρ k (ω k)) (h : N.HasSRNLoop r) :
    ¬ N.IsDynamicallyControllableRevealing ρ Ω r :=
  fun ⟨_, hv, hd⟩ => (hd.plays (rev := fun k d => min (ρ k d) d) hN hv hΩ hne fun ω h k =>
    ⟨le_min (hρ ω h k) (hΩ.isSituation ω h k).1, min_le_right _ _,
      min_le_left _ _⟩).not_hasSRNLoop h

omit [DecidableEq K] in
/-- **Every dynamic strategy is dynamic if durations are revealed earlier**, at the times that `ρ`
gives. The strategy need not meet the requirements. For `ρ k d = N.lower k` this is Lemma 4 of
[CairoRizzi2017][CairoRizzi2017]. -/
theorem IsDynamicOn.revealing [Finite V] {σ : (K → G) → V → G} {ρ : K → G → G}
    (hd : N.IsDynamicOn Ω σ r) (hf : ∀ ω ∈ Ω, ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k)
    (hpos : ∀ ω ∈ Ω, ∀ k, 0 < ω k) (hρ : ∀ ω ∈ Ω, ∀ k, ρ k (ω k) ≤ ω k) :
    N.IsDynamicRevealing ρ Ω σ r := by
  intro ω₁ h₁ ω₂ h₂ x hx e
  refine (hd.isDynamicRevealing.reveals hf fun ω h k => ⟨hpos ω h k, le_rfl, le_rfl⟩).agree h₁ h₂
    (t := σ ω₁ x) (fun j hj => ?_) (min_le_left _ _) fun j hj => absurd ⟨j, hj⟩ hx
  have hs : ∀ {ω}, ω ∈ Ω → r.Seen (σ ω (N.act j) + ω j) (σ ω₁ x) →
      (j, ω j) ∈ N.revealedHistory ρ (σ ω) (σ ω₁ x) r := fun {ω} h hs =>
    ⟨hs.mono (add_le_add_right (hρ ω h j) _) le_rfl, by simp [hf ω h]⟩
  refine ⟨fun h => hj ?_, fun h => hj ?_⟩
  · have : σ ω₂ (N.tgt j) - σ ω₂ (N.act j) = ω₁ j := (e.subset (hs h₁ h)).2
    simpa [hf ω₂ h₂] using this.symm
  · have : σ ω₁ (N.tgt j) - σ ω₁ (N.act j) = ω₂ j := (e.superset (hs h₂ h)).2
    simpa [hf ω₁ h₁] using this

omit [DecidableEq K] in
/-- **A semi-reducible negative loop rules out dynamic controllability with instantaneous reaction**
also when least durations may be `0`, if times are densely ordered and greatest durations are
positive. The proof uses only the situations with positive durations. -/
theorem not_isDynamicallyControllable_of_hasSRNLoop_of_dense [Finite V] [DenselyOrdered G]
    (hl : ∀ k, 0 ≤ N.lower k) (hu : ∀ k, N.lower k ≤ N.upper k) (hpos : ∀ k, 0 < N.upper k)
    (h : N.HasSRNLoop .instantaneous) : ¬ N.IsDynamicallyControllable .instantaneous := by
  rintro ⟨σ, hv, hd⟩
  classical
  have hup : ∀ {ω} {k : K} {v}, (∀ k, N.lower k ≤ ω k ∧ ω k ≤ N.upper k ∧ 0 < ω k) →
      N.lower k ≤ v ∧ v ≤ N.upper k ∧ 0 < v → ∀ j, N.lower j ≤ Function.update ω k v j ∧
        Function.update ω k v j ≤ N.upper j ∧ 0 < Function.update ω k v j := fun {ω k v} h hv =>
    (Function.forall_update_iff ω fun j d => N.lower j ≤ d ∧ d ≤ N.upper j ∧ 0 < d).mpr
      ⟨hv, fun j _ => h j⟩
  have hs : ∀ {ω : K → G}, (∀ k, N.lower k ≤ ω k ∧ ω k ≤ N.upper k ∧ 0 < ω k) → N.IsSituation ω :=
    fun h k => ⟨(h k).1, (h k).2.1⟩
  refine (IsDynamicOn.plays (Ω := {ω | ∀ k, N.lower k ≤ ω k ∧ ω k ≤ N.upper k ∧ 0 < ω k})
    (fun ω₁ h₁ ω₂ h₂ => hd ω₁ ω₂ (hs h₁) (hs h₂))
    ⟨fun ω h => hv.follows ω (hs h), fun ω h => hv.meets ω (hs h)⟩ hs
    (fun k => ⟨hu k, le_rfl, hpos k⟩) (fun h k => hup h ⟨hu k, le_rfl, hpos k⟩)
    (fun {ω} h {k u} hle => ?_) fun h k => (h k).2.2).not_hasSRNLoop h
  obtain ⟨hk, hk', hd⟩ := h k
  rcases (hl k).lt_or_eq with h0 | h0
  · exact hle _ hk (hup h ⟨le_rfl, hu k, h0⟩)
  · by_contra hu
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min (h0 ▸ not_le.mp hu : 0 < u) hd)
    have hv'' := hv'.le.trans (min_le_right _ _)
    exact (hle v hv'' (hup h ⟨h0 ▸ hv.le, hv''.trans hk', hv⟩)).not_gt
      (hv'.trans_le (min_le_left _ _))

omit [DecidableEq K] in
/-- **A semi-reducible negative loop rules out causal controllability**, for the rules of
instantaneous reaction. Durations may be `0`. -/
theorem not_isCausallyControllable_of_hasSRNLoop [Finite V] (hl : ∀ k, 0 ≤ N.lower k)
    (hu : ∀ k, N.lower k ≤ N.upper k) (h : N.HasSRNLoop .instantaneous) :
    ¬ N.IsCausallyControllable := by
  classical
  exact fun ⟨_, hσ⟩ => (hσ.plays hl hu).not_hasSRNLoop h

omit [DecidableEq K] in
/-- **Forgetting the order within an instant**: a causally controllable network is dynamically
controllable with instantaneous reaction. The example `overlap` in `BackPropagation` refutes the
converse. -/
theorem IsCausallyControllable.isDynamicallyControllable [Finite V] (hl : ∀ k, 0 ≤ N.lower k)
    (h : N.IsCausallyControllable) : N.IsDynamicallyControllable .instantaneous := by
  classical
  obtain ⟨σ, hσ⟩ := h
  by_cases hu : ∀ k, N.lower k ≤ N.upper k
  · have hv : N.IsViable fun ω v => (ofLex (σ ω v)).1 :=
      ⟨fun ω h k => congrArg (fun p => (ofLex p).1) (hσ.follows ω h k), hσ.meets⟩
    refine ⟨_, hv, fun ω₁ ω₂ h₁ h₂ x hx hist => congrArg (fun p => (ofLex p).1)
      ((hσ.plays hl hu).agree h₁ h₂ (t := σ ω₁ x)
        (fun j hj => ⟨fun hs => hj ?_, fun hs => hj ?_⟩) (min_le_left _ _)
        fun j hj => absurd ⟨j, hj⟩ hx)⟩
    · have := hist ▸ (hv.mem_history (r := .instantaneous) h₁).mpr
        ⟨Prod.Lex.monotone_fst _ _ ((hσ.follows ω₁ h₁ j).trans_le (le_of_lt hs)), rfl⟩
      exact ((hv.mem_history h₂).mp this).2.symm
    · have := hist.symm ▸ (hv.mem_history (r := .instantaneous) h₂).mpr
        ⟨Prod.Lex.monotone_fst _ _ ((hσ.follows ω₂ h₂ j).trans_le (le_of_lt hs)), rfl⟩
      exact ((hv.mem_history h₁).mp this).2
  · have hn ω : ¬ N.IsSituation ω := fun h => hu fun k => (h k).1.trans (h k).2
    exact ⟨0, ⟨fun ω h => absurd h (hn ω), fun ω h => absurd h (hn ω)⟩,
      fun ω _ h => absurd h (hn ω)⟩

end Cslib.Algorithms.TemporalNetworks.STNU
