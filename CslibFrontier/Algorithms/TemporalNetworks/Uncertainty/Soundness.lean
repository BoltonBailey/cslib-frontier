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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Order

/-!
# A semi-reducible negative loop rules out dynamic controllability

This is the first half of the fundamental theorem of simple temporal networks with uncertainty.
Every edge that the rules generate states a constraint that a viable dynamic strategy meets
(`Plays.holds_of_rule`), so a loop without lower-case edges has nonnegative length. The rules are
sound because the agent cannot tell apart two situations that differ only in links that it does not
know to have ended (`Plays.agree`). One proof covers both values of `Reaction` and causal
strategies, whose times also carry an order within an instant.

An upper-case edge `D → A` of length `w` for the link from `A` to `C` with bounds `x` and `y` is
usually read as a wait: `D` comes at least `-w` after `A`, or after `C`. It is read here as the
constraint `C ≤ D + w + y`, which implies the wait (`Plays.wait`) and passes through each rule by
one inequality.

## Main results

* `STNU.not_isDynamicallyControllable_of_hasSRNLoop`: a semi-reducible negative loop rules out
  dynamic controllability.
* `STNU.IsDynamic.le_of_generates`, `STNU.IsDynamic.wait_of_generates`: every viable dynamic
  strategy respects the generated ordinary edges and waits.
* `STNU.not_isDynamicallyControllable_of_hasSRNLoop_of_dense`: for instantaneous reaction and
  densely ordered times, also when least durations may be `0`.
* `STNU.not_isCausallyControllable_of_hasSRNLoop`: it also rules out causal controllability.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 3, Theorems 3 and 4, for delayed reaction.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G T : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
variable {N : STNU V K G} {P : G → Prop} {π : T →+ G} {dur : G → T} {σ : (K → G) → V → T}
variable {r r' : Reaction}

/-- A situation all of whose durations satisfy `P`. -/
private def Allowed (N : STNU V K G) (P : G → Prop) (ω : K → G) : Prop :=
  N.IsSituation ω ∧ ∀ k, P (ω k)

/-- What the soundness of the rules for `r` uses of a strategy. Its times are in `T`, and `π` gives
the time that the requirements see. A link of duration `d` takes `dur d` in `T`. The agent sees what
`r'` lets it see, in the order of `T`. Only situations with durations in `P` are used. The least
duration of a link need not be in `P`, but must be a limit of durations that are. -/
private structure Plays (N : STNU V K G) (P : G → Prop) (π : T →+ G) (dur : G → T)
    (σ : (K → G) → V → T) (r r' : Reaction) : Prop where
  lower_le_upper : ∀ k, N.lower k ≤ N.upper k
  upper_mem : ∀ k, P (N.upper k)
  le_lower : ∀ {k d u}, N.lower k ≤ d → P d →
    (∀ v, N.lower k ≤ v → v ≤ d → P v → u ≤ v) → u ≤ N.lower k
  mono : Monotone π
  dur_mono : Monotone dur
  dur_pos : ∀ {d k}, N.lower k ≤ d → P d → 0 < dur d
  map_dur : ∀ d, π (dur d) = d
  not_seen : ∀ {s t : T} {w : G}, r.Guard w → π t ≤ π s + w → ¬ r'.Seen s t
  follows : ∀ {ω}, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + dur (ω k)
  meets : ∀ {ω}, N.IsSituation ω → ∀ i j, (π (σ ω j) : WithTop G) ≤ π (σ ω i) + N.req i j
  dynamic : ∀ {ω₁ ω₂}, N.IsSituation ω₁ → N.IsSituation ω₂ → ∀ {x}, ¬ N.IsContingent x →
    (∀ k, r'.Seen (σ ω₁ (N.tgt k)) (σ ω₁ x) ∨ r'.Seen (σ ω₂ (N.tgt k)) (σ ω₁ x) →
      ω₁ k = ω₂ k ∧ σ ω₁ (N.tgt k) = σ ω₂ (N.tgt k)) → σ ω₁ x = σ ω₂ x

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
  [IsOrderedAddMonoid T] in
/-- Two situations are known alike at `t` if the links known to have ended in either agree. -/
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

/-- A viable dynamic strategy in the sense of `IsDynamicallyControllable`. -/
private theorem IsDynamic.plays {σ : (K → G) → V → G} {P : G → Prop} (hd : N.IsDynamic σ r)
    (hv : N.IsViable σ) (hu : ∀ k, N.lower k ≤ N.upper k) (hP : ∀ k, P (N.upper k))
    (hl : ∀ {k d u}, N.lower k ≤ d → P d →
      (∀ v, N.lower k ≤ v → v ≤ d → P v → u ≤ v) → u ≤ N.lower k)
    (hpos : ∀ {d k}, N.lower k ≤ d → P d → 0 < d) : N.Plays P (.id G) id σ r r where
  lower_le_upper := hu
  upper_mem := hP
  le_lower := hl
  mono := monotone_id
  dur_mono := monotone_id
  dur_pos := hpos
  map_dur _ := rfl
  not_seen := Reaction.Guard.not_seen
  follows {ω} h := hv.follows ω h
  meets {ω} h := hv.meets ω h
  dynamic {ω₁ ω₂} h₁ h₂ x hx h := hd ω₁ ω₂ h₁ h₂ x hx <|
    (Set.ext fun _ => hv.mem_history h₁).trans <|
      (setOf_seen_eq h).trans (Set.ext fun _ => hv.mem_history h₂).symm

private theorem IsDynamic.plays_of_wellFormed {σ : (K → G) → V → G} (hd : N.IsDynamic σ r)
    (hN : N.WellFormed) (hv : N.IsViable σ) : N.Plays (fun _ => True) (.id G) id σ r r :=
  hd.plays hv hN.lower_le_upper (fun _ => trivial)
    (fun {_ _ _} hd _ h => h _ le_rfl hd trivial) fun {_ k} h _ => (hN.lower_pos k).trans_le h

private theorem IsCausal.plays {σ : (K → G) → V → G ×ₗ ℤ} (hσ : N.IsCausal σ)
    (hl : ∀ k, 0 ≤ N.lower k) (hu : ∀ k, N.lower k ≤ N.upper k) :
    N.Plays (fun _ => True) (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G) rankedDuration σ
      .instantaneous .delayed where
  lower_le_upper := hu
  upper_mem _ := trivial
  le_lower hd _ h := h _ le_rfl hd trivial
  mono := Prod.Lex.monotone_fst
  dur_mono := rankedDuration_mono
  dur_pos {_ k} hd _ := rankedDuration_pos ((hl k).trans hd)
  map_dur _ := rfl
  not_seen {s t w} hw h hs := by
    have := Prod.Lex.monotone_fst _ _ (le_of_lt hs)
    simp only [Reaction.Guard] at hw
    have h : (ofLex t).1 ≤ (ofLex s).1 + w := h
    grind
  follows {ω} h := hσ.follows ω h
  meets {ω} h := hσ.meets ω h
  dynamic {ω₁ ω₂} h₁ h₂ x hx h := hσ.dynamic ω₁ ω₂ h₁ h₂ x hx (setOf_seen_eq h)

omit [IsOrderedAddMonoid G] in
private theorem Plays.lt_tgt (hp : N.Plays P π dur σ r r') {ω : K → G} (h : N.Allowed P ω)
    (k : K) : σ ω (N.act k) < σ ω (N.tgt k) := by
  rw [hp.follows h.1]; exact lt_add_of_pos_right _ (hp.dur_pos (h.1 k).1 (h.2 k))

omit [IsOrderedAddMonoid G] [IsOrderedAddMonoid T] in
/-- The end of a link, as the requirements see it. -/
private theorem Plays.map_tgt (hp : N.Plays P π dur σ r r') {ω : K → G} (h : N.Allowed P ω)
    (k : K) : π (σ ω (N.tgt k)) = π (σ ω (N.act k)) + ω k := by
  rw [hp.follows h.1, map_add, hp.map_dur]

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem allowed_update [DecidableEq K] {ω : K → G} (h : N.Allowed P ω) (k : K)
    {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k ∧ P v) :
    N.Allowed P (Function.update ω k v) := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hjk : j = k
  · subst hjk; simpa using ⟨hv.1, hv.2.1⟩
  · simpa [Function.update_of_ne hjk] using h.1 j
  · subst hjk; simpa using hv.2.2
  · simpa [Function.update_of_ne hjk] using h.2 j

omit [IsOrderedAddMonoid G] in
/-- **Agreement.** If no link on which two situations differ is known to have ended at `t`, a
time-point executed by `t` in one of them, other than the end of such a link, is executed at the
same time in both. -/
private theorem Plays.agree [Finite V] (hp : N.Plays P π dur σ r r') {ω₁ ω₂ : K → G}
    (h₁ : N.Allowed P ω₁) (h₂ : N.Allowed P ω₂) {t : T}
    (hdiff : ∀ j, ω₁ j ≠ ω₂ j →
      ¬ r'.Seen (σ ω₁ (N.tgt j)) t ∧ ¬ r'.Seen (σ ω₂ (N.tgt j)) t)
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
    · exact a1 (.of_lt h)
    · exact a2 (.of_lt h)
  by_cases hc : N.IsContingent z
  · obtain ⟨j, rfl⟩ := hc
    have hA := hbefore (N.act j) (min_lt_min (hp.lt_tgt h₁ j) (hp.lt_tgt h₂ j))
    exact hzne (by rw [hp.follows h₁.1, hp.follows h₂.1, hA, hzj j rfl])
  · have key : ∀ j, r'.Seen (σ ω₁ (N.tgt j)) (min (σ ω₁ z) (σ ω₂ z)) ∨
        r'.Seen (σ ω₂ (N.tgt j)) (min (σ ω₁ z) (σ ω₂ z)) → ω₁ j = ω₂ j ∧
          σ ω₁ (N.tgt j) = σ ω₂ (N.tgt j) := by
      intro j hj
      have hj' : ω₁ j = ω₂ j := by
        by_contra hjne
        obtain ⟨a1, a2⟩ := hdiff j hjne
        rcases hj with hj | hj
        · exact a1 (hj.mono le_rfl hzt)
        · exact a2 (hj.mono le_rfl hzt)
      suffices h : σ ω₁ (N.act j) = σ ω₂ (N.act j) from
        ⟨hj', by rw [hp.follows h₁.1, hp.follows h₂.1, hj', h]⟩
      refine hbefore _ (min_lt_iff.mpr ?_)
      rcases hj with hj | hj
      · exact .inl ((hp.lt_tgt h₁ j).trans_le hj.le)
      · exact .inr ((hp.lt_tgt h₂ j).trans_le hj.le)
    rcases min_choice (σ ω₁ z) (σ ω₂ z) with hm | hm
    · rw [hm] at key
      exact hzne (hp.dynamic h₁.1 h₂.1 hc key)
    · rw [hm] at key
      exact hzne (hp.dynamic h₂.1 h₁.1 hc fun k hk => (key k hk.symm).imp .symm .symm).symm

omit [IsOrderedAddMonoid G] in
/-- Changing the duration of one link does not move its activation. -/
private theorem Plays.act_update [Finite V] [DecidableEq K] (hp : N.Plays P π dur σ r r')
    {ω : K → G} (h : N.Allowed P ω) (k : K) {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k ∧ P v) :
    σ (Function.update ω k v) (N.act k) = σ ω (N.act k) := by
  have h' := allowed_update h k hv
  refine (hp.agree h h' (t := min (σ ω (N.act k)) (σ (Function.update ω k v) (N.act k)))
    ?_ le_rfl ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    exact ⟨fun hs => ((hp.lt_tgt h j).trans_le (hs.le.trans (min_le_left _ _))).false,
      fun hs => ((hp.lt_tgt h' j).trans_le (hs.le.trans (min_le_right _ _))).false⟩
  · intro j hj
    have hjk : j ≠ k := by
      rintro rfl
      exact (hp.lt_tgt h j).ne (congrArg _ hj.symm)
    exact (Function.update_of_ne hjk _ _).symm

omit [IsOrderedAddMonoid G] in
/-- A time-point executed before the end of a link is known does not move when only the duration of
that link changes. -/
private theorem Plays.agree_update [Finite V] [DecidableEq K] (hp : N.Plays P π dur σ r r')
    {ω : K → G} (h : N.Allowed P ω) (k : K) {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k ∧ P v)
    {t : T} (ht : ¬ r'.Seen (σ ω (N.act k) + dur (ω k)) t)
    (ht' : ¬ r'.Seen (σ ω (N.act k) + dur v) t)
    {x : V} (hx : min (σ ω x) (σ (Function.update ω k v) x) ≤ t) (hne : N.tgt k ≠ x) :
    σ (Function.update ω k v) x = σ ω x := by
  have h' := allowed_update h k hv
  refine (hp.agree h h' ?_ hx ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    refine ⟨by rw [hp.follows h.1 j]; exact ht, ?_⟩
    rw [hp.follows h'.1 j, hp.act_update h j hv, Function.update_self]
    exact ht'
  · rintro j rfl
    exact (Function.update_of_ne (fun e => hne (congrArg N.tgt e.symm)) _ _).symm

omit [IsOrderedAddMonoid G] in
/-- The same when the duration becomes shorter: it is enough that the earlier end is not known. -/
private theorem Plays.agree_shorten [Finite V] [DecidableEq K] (hp : N.Plays P π dur σ r r')
    {ω : K → G} (h : N.Allowed P ω) (k : K) {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k ∧ P v)
    (hle : v ≤ ω k) {x : V}
    (hs : ¬ r'.Seen (σ ω (N.act k) + dur v) (σ (Function.update ω k v) x)) (hne : N.tgt k ≠ x) :
    σ (Function.update ω k v) x = σ ω x :=
  hp.agree_update h k hv
    (fun h' => hs (h'.mono (by have := hp.dur_mono hle; gcongr) le_rfl)) hs (min_le_right _ _) hne

/-- **The wait.** If the end of a link is always within `u` of `d`, then `d` waits for
`upper - u` after the activation or for the end of the link. -/
private theorem Plays.wait [Finite V] (hp : N.Plays P π dur σ r r') (k : K) {d : V} {u : G}
    (hord : ∀ ω, N.Allowed P ω → π (σ ω (N.tgt k)) ≤ π (σ ω d) + u)
    {ω : K → G} (h : N.Allowed P ω) :
    π (σ ω (N.act k)) ≤ π (σ ω d) + u - N.upper k ∨ σ ω (N.tgt k) ≤ σ ω d := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfar, hlt⟩ := hcon
  have hv : N.lower k ≤ N.upper k ∧ N.upper k ≤ N.upper k ∧ P (N.upper k) :=
    ⟨hp.lower_le_upper k, le_rfl, hp.upper_mem k⟩
  have h' := allowed_update h k hv
  have e := hp.follows h.1 k
  have hd : σ (Function.update ω k (N.upper k)) d = σ ω d :=
    hp.agree_update h k hv (t := σ ω d) (fun hs => absurd hs.le (e ▸ hlt).not_ge)
      (fun hs => absurd (hs.mono (by have := hp.dur_mono (h.1 k).2; gcongr) le_rfl).le
        (e ▸ hlt).not_ge)
      (min_le_left _ _)
      (fun hc => absurd (hc ▸ hlt) (lt_irrefl _))
  have := hord _ h'
  rw [hp.map_tgt h' k, hp.act_update h k hv, Function.update_self, hd] at this
  grind

/-- What an edge says of a strategy. An upper-case edge `d → A` of length `w` for the link from
`A` to `C` with upper bound `y` is read as `C ≤ d + w + y`; the wait follows by `Plays.wait`. -/
private def Holds (N : STNU V K G) (P : G → Prop) (π : T →+ G) (σ : (K → G) → V → T)
    (e : Edge V K G) : Prop :=
  match e.label with
  | .ordinary => ∀ ω, N.Allowed P ω → π (σ ω e.dst) ≤ π (σ ω e.src) + e.weight
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = N.lower k
  | .upper k => e.dst = N.act k ∧ ∀ ω, N.Allowed P ω →
      π (σ ω (N.tgt k)) ≤ π (σ ω e.src) + e.weight + N.upper k

omit [IsOrderedAddMonoid G] [IsOrderedAddMonoid T] in
private theorem Plays.holds_of_hasEdge (hp : N.Plays P π dur σ r r') {e : Edge V K G}
    (h : N.HasEdge e) : N.Holds P π σ e := by
  cases h with
  | @requirement i j w h =>
    intro ω hω
    have := hp.meets hω.1 i j
    rw [h] at this
    exact_mod_cast this
  | lower k => exact ⟨rfl, rfl, rfl⟩
  | upper k => exact ⟨rfl, fun ω _ => by simp⟩

/-- **Every rule is sound.** -/
private theorem Plays.holds_of_rule [Finite V] (hp : N.Plays P π dur σ r r')
    {es : List (Edge V K G)} {e : Edge V K G} (h : N.Rule r es e)
    (hes : ∀ e ∈ es, N.Holds P π σ e) : N.Holds P π σ e := by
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
    refine hp.le_lower (h.1 k).1 (h.2 k) fun u hu hu' hP => ?_
    have hv : N.lower k ≤ u ∧ u ≤ N.upper k ∧ P u := ⟨hu, hu'.trans (h.1 k).2, hP⟩
    have h' := allowed_update h k hv
    have := h2 _ h'
    simp only at this ⊢
    have hs := hp.not_seen hw this
    rw [hp.follows h'.1 k, hp.act_update h k hv, Function.update_self] at hs
    rw [hp.map_tgt h' k, hp.act_update h k hv, Function.update_self] at this
    have hne : N.tgt k ≠ f := by
      rintro rfl
      cases r with
      | delayed => exact hf rfl rfl
      | instantaneous =>
        have := h2 _ h'
        simp only [Reaction.Guard] at this hw
        grind
    rw [hp.agree_shorten h k hv hu' hs hne] at this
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
    refine hp.le_lower (h.1 k).1 (h.2 k) fun u hu hu' hP => ?_
    have hv : N.lower k ≤ u ∧ u ≤ N.upper k ∧ P u := ⟨hu, hu'.trans (h.1 k).2, hP⟩
    have h' := allowed_update h k hv
    have hC := hp.follows h'.1 k
    rw [hp.act_update h k hv, Function.update_self] at hC
    have e := hp.map_tgt h j
    have e' := hp.map_tgt h' j
    rw [Function.update_of_ne hjk] at e'
    have hwait := hp.wait j (d := N.tgt k) (u := w + N.upper j)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h'
    have hA : σ (Function.update ω k u) (N.act j) = σ ω (N.act j) := by
      have hs : ¬ r'.Seen (σ ω (N.act k) + dur u)
          (σ (Function.update ω k u) (N.act j)) := by
        rw [← hC]
        rcases hwait with hwait | hwait
        · exact hp.not_seen hw (by grind)
        · exact fun hs => ((hp.lt_tgt h' j).trans_le (hwait.trans hs.le)).false
      refine hp.agree_shorten h k hv hu' hs fun hc => ?_
      cases r with
      | delayed => exact hf rfl hc
      | instantaneous =>
        rw [hc] at hwait
        simp only [Reaction.Guard] at hw
        rcases hwait with hwait | hwait
        · grind
        · exact ((hp.lt_tgt h' j).trans_le hwait).false
    have := h2 _ h'
    simp only at this ⊢
    rw [hp.map_tgt h' k, hp.act_update h k hv, Function.update_self] at this
    grind
  | labelRemoval d a z k hz =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hes
    obtain ⟨ha, h2⟩ := hes
    simp only at ha
    subst ha
    intro ω h
    have e := hp.map_tgt h k
    have := (h.1 k).1
    simp only
    rcases hp.wait k (d := d) (u := z + N.upper k)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h with hw | hw
    · grind
    · have := hp.mono hw
      grind

omit [IsOrderedAddMonoid T] in
/-- A path all of whose edges hold, none of them lower-case, bounds the schedule in which every
link takes its greatest duration. -/
private theorem Plays.le_of_isWalk (hp : N.Plays P π dur σ r r') {v : V} :
    ∀ {es : List (Edge V K G)} {u : V},
    (edgeGraph V K G).IsWalk (fun e => N.Holds P π σ e ∧ ∀ k, e.label ≠ .lower k) u v es →
      π (σ N.upper v) ≤ π (σ N.upper u) + (edgeGraph V K G).walkWeight es
  | [], u, h => by
    obtain rfl : u = v := h
    simp
  | ⟨s, l, w, d⟩ :: es, u, ⟨hs, ⟨he, hl⟩, h⟩ => by
    have hω : N.Allowed P N.upper :=
      ⟨fun k => ⟨hp.lower_le_upper k, le_rfl⟩, hp.upper_mem⟩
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

private theorem Plays.not_hasSRNLoop [Finite V] (hp : N.Plays P π dur σ r r') :
    ¬ N.HasSRNLoop r := by
  rintro ⟨u, es, hw, ⟨es', hes', hl⟩, hneg⟩
  have key := isWalk_of_reflTransGen_transforms hp.holds_of_rule hes'
    (hw.mono fun e he => hp.holds_of_hasEdge (hw.mem e he))
  have := hp.le_of_isWalk (key.1.mono fun e he => ⟨key.2.2 e he, hl e he⟩)
  rw [key.2.1] at this
  exact absurd this (not_le.mpr (add_lt_of_neg_right _ hneg))

/-- **Generated ordinary edges are sound**: every viable dynamic strategy meets them. -/
theorem IsDynamic.le_of_generates [Finite V] {σ : (K → G) → V → G} (hd : N.IsDynamic σ r)
    (hN : N.WellFormed) (hv : N.IsViable σ) {u v : V} {w : G} (h : N.Generates r none u v w)
    {ω : K → G} (hω : N.IsSituation ω) : σ ω v ≤ σ ω u + w :=
  have hp := hd.plays_of_wellFormed hN hv
  h.of_rules (fun _ => hp.holds_of_hasEdge) hp.holds_of_rule ω ⟨hω, fun _ => trivial⟩

/-- **Generated upper-case edges are waits**: in every viable dynamic strategy, an upper-case edge
of length `w` from `d` makes `d` come at least `-w` after the activation of the link, or not before
the link ends. -/
theorem IsDynamic.wait_of_generates [Finite V] {σ : (K → G) → V → G} (hd : N.IsDynamic σ r)
    (hN : N.WellFormed) (hv : N.IsViable σ) {k : K} {d a : V} {w : G}
    (h : N.Generates r (some k) d a w) {ω : K → G} (hω : N.IsSituation ω) :
    σ ω (N.act k) ≤ σ ω d + w ∨ σ ω (N.tgt k) ≤ σ ω d := by
  have hp := hd.plays_of_wellFormed hN hv
  obtain ⟨-, h⟩ := h.of_rules (fun _ => hp.holds_of_hasEdge) hp.holds_of_rule
  have := hp.wait k (d := d) (u := w + N.upper k) (fun ω hω => by
    have := h ω hω
    rwa [add_assoc] at this) ⟨hω, fun _ => trivial⟩
  refine this.imp_left fun h => h.trans_eq ?_
  simp [← add_assoc]

/-- **A semi-reducible negative loop rules out dynamic controllability**
([Hunsberger2016][Hunsberger2016], Theorem 4, for delayed reaction). -/
theorem not_isDynamicallyControllable_of_hasSRNLoop [Finite V] (hN : N.WellFormed)
    (h : N.HasSRNLoop r) : ¬ N.IsDynamicallyControllable r :=
  fun ⟨_, hv, hd⟩ => (hd.plays_of_wellFormed hN hv).not_hasSRNLoop h

/-- **A semi-reducible negative loop rules out dynamic controllability with instantaneous reaction**
also when least durations may be `0`, if times are densely ordered and greatest durations are
positive. The proof uses only the situations with positive durations. -/
theorem not_isDynamicallyControllable_of_hasSRNLoop_of_dense [Finite V] [DenselyOrdered G]
    (hl : ∀ k, 0 ≤ N.lower k) (hu : ∀ k, N.lower k ≤ N.upper k) (hpos : ∀ k, 0 < N.upper k)
    (h : N.HasSRNLoop .instantaneous) : ¬ N.IsDynamicallyControllable .instantaneous := by
  rintro ⟨σ, hv, hd⟩
  refine (hd.plays (P := (0 < ·)) hv hu hpos (fun {k d u} hk hd h => ?_)
    fun _ h => h).not_hasSRNLoop h
  rcases (hl k).lt_or_eq with h0 | h0
  · exact h _ le_rfl hk h0
  · by_contra hu
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min (h0 ▸ not_le.mp hu : 0 < u) hd)
    exact (h v (h0 ▸ hv.le) (hv'.le.trans (min_le_right _ _)) hv).not_gt
      (hv'.trans_le (min_le_left _ _))

/-- **A semi-reducible negative loop rules out causal controllability**, for the rules of
instantaneous reaction. Durations may be `0`. -/
theorem not_isCausallyControllable_of_hasSRNLoop [Finite V] (hl : ∀ k, 0 ≤ N.lower k)
    (hu : ∀ k, N.lower k ≤ N.upper k) (h : N.HasSRNLoop .instantaneous) :
    ¬ N.IsCausallyControllable :=
  fun ⟨_, hσ⟩ => (hσ.plays hl hu).not_hasSRNLoop h

/-- **Forgetting the order within an instant**: a causally controllable network is dynamically
controllable with instantaneous reaction. The example `overlap` in `BackPropagation` refutes the
converse. -/
theorem IsCausallyControllable.isDynamicallyControllable [Finite V] (hl : ∀ k, 0 ≤ N.lower k)
    (h : N.IsCausallyControllable) : N.IsDynamicallyControllable .instantaneous := by
  obtain ⟨σ, hσ⟩ := h
  by_cases hu : ∀ k, N.lower k ≤ N.upper k
  · have hv : N.IsViable fun ω v => (ofLex (σ ω v)).1 :=
      ⟨fun ω h k => congrArg (fun p => (ofLex p).1) (hσ.follows ω h k), hσ.meets⟩
    refine ⟨_, hv, fun ω₁ ω₂ h₁ h₂ x hx hist => congrArg (fun p => (ofLex p).1)
      ((hσ.plays hl hu).agree ⟨h₁, fun _ => trivial⟩ ⟨h₂, fun _ => trivial⟩ (t := σ ω₁ x)
        (fun j hj => ⟨fun hs => hj ?_, fun hs => hj ?_⟩) (min_le_left _ _)
        fun j hj => absurd ⟨j, hj⟩ hx)⟩
    · have := hist ▸ (hv.mem_history (r := .instantaneous) h₁).mpr
        ⟨Prod.Lex.monotone_fst _ _ (le_of_lt hs), rfl⟩
      exact ((hv.mem_history h₂).mp this).2.symm
    · have := hist.symm ▸ (hv.mem_history (r := .instantaneous) h₂).mpr
        ⟨Prod.Lex.monotone_fst _ _ (le_of_lt hs), rfl⟩
      exact ((hv.mem_history h₁).mp this).2
  · have hn ω : ¬ N.IsSituation ω := fun h => hu fun k => (h k).1.trans (h k).2
    exact ⟨0, ⟨fun ω h => absurd h (hn ω), fun ω h => absurd h (hn ω)⟩,
      fun ω _ h => absurd h (hn ω)⟩

end Cslib.Algorithms.TemporalNetworks.STNU
