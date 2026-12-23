/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Order

/-!
# A semi-reducible negative loop rules out dynamic controllability

This is the first half of the fundamental theorem of simple temporal networks with uncertainty.
Every edge that the rules generate states a constraint that a viable dynamic strategy meets
(`Plays.holds_of_rule`), so a loop without lower-case edges has nonnegative length. The rules are
sound because the agent cannot tell apart two situations that differ only in links that it does not
know to have ended (`Plays.agree`). The proof covers both values of `Reaction`: delayed and
instantaneous.

An upper-case edge `D → A` of length `w` for the link from `A` to `C` with bounds `x` and `y` is
usually read as a wait: `D` comes at least `-w` after `A`, or after `C`. It is read here as the
constraint `C ≤ D + w + y`, which implies the wait (`Plays.wait`) and passes through each rule by
one inequality.

## Main results

* `STNU.not_isDynamicallyControllable_of_hasSRNLoop`: a semi-reducible negative loop rules out
  dynamic controllability.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 3, Theorems 3 and 4, for delayed reaction.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {N : STNU V K G} {σ : (K → G) → V → G} {r : Reaction}

/-- What the soundness of the rules uses of a strategy. -/
private structure Plays (N : STNU V K G) (σ : (K → G) → V → G) (r : Reaction) : Prop where
  wf : N.WellFormed
  viable : N.IsViable σ
  dynamic : N.IsDynamic σ r

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem Reaction.Seen.of_lt {s t : G} (h : s < t) : r.Seen s t := by
  cases r <;> simp [Seen, h, h.le]

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem Reaction.Seen.le {s t : G} (h : r.Seen s t) : s ≤ t := by
  cases r <;> simp only [Seen] at h <;> order

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem Reaction.Seen.mono {s s' t t' : G} (h : r.Seen s t) (hs : s' ≤ s) (ht : t ≤ t') :
    r.Seen s' t' := by
  cases r <;> simp only [Seen] at h ⊢ <;> order

private theorem Reaction.Guard.not_seen {s t w : G} (hw : r.Guard w) (h : t ≤ s + w) :
    ¬ r.Seen s t := by
  cases r <;> simp only [Guard, Seen, not_lt, not_le] at hw ⊢ <;> grind

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem isSituation_update [DecidableEq K] {ω : K → G} (h : N.IsSituation ω) (k : K)
    {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k) : N.IsSituation (Function.update ω k v) := by
  intro j
  by_cases hjk : j = k
  · subst hjk; simpa using hv
  · simpa [Function.update_of_ne hjk] using h j

/-- **Agreement.** If no link on which two situations differ is known to have ended at `t`, a
time-point executed by `t` in one of them, other than the end of such a link, is executed at the
same time in both. -/
private theorem Plays.agree [Finite V] (hp : N.Plays σ r) {ω₁ ω₂ : K → G} (h₁ : N.IsSituation ω₁)
    (h₂ : N.IsSituation ω₂) {t : G}
    (hdiff : ∀ j, ω₁ j ≠ ω₂ j → ¬ r.Seen (σ ω₁ (N.tgt j)) t ∧ ¬ r.Seen (σ ω₂ (N.tgt j)) t)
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
    have e₁ := hp.viable.follows ω₁ h₁ j
    have e₂ := hp.viable.follows ω₂ h₂ j
    have p₁ := (hp.wf.lower_pos j).trans_le (h₁ j).1
    have p₂ := (hp.wf.lower_pos j).trans_le (h₂ j).1
    have hA := hbefore (N.act j) (min_lt_min (by rw [e₁]; exact lt_add_of_pos_right _ p₁)
      (by rw [e₂]; exact lt_add_of_pos_right _ p₂))
    exact hzne (by rw [e₁, e₂, hA, hzj j rfl])
  · have hist : N.history (σ ω₁) (min (σ ω₁ z) (σ ω₂ z)) r =
        N.history (σ ω₂) (min (σ ω₁ z) (σ ω₂ z)) r := by
      have key : ∀ j, r.Seen (σ ω₁ (N.tgt j)) (min (σ ω₁ z) (σ ω₂ z)) ∨
          r.Seen (σ ω₂ (N.tgt j)) (min (σ ω₁ z) (σ ω₂ z)) → ω₁ j = ω₂ j ∧
            σ ω₁ (N.tgt j) = σ ω₂ (N.tgt j) := by
        intro j hj
        have hj' : ω₁ j = ω₂ j := by
          by_contra hjne
          obtain ⟨a1, a2⟩ := hdiff j hjne
          rcases hj with hj | hj
          · exact a1 (hj.mono le_rfl hzt)
          · exact a2 (hj.mono le_rfl hzt)
        have e₁ := hp.viable.follows ω₁ h₁ j
        have e₂ := hp.viable.follows ω₂ h₂ j
        have p₁ := (hp.wf.lower_pos j).trans_le (h₁ j).1
        have p₂ := (hp.wf.lower_pos j).trans_le (h₂ j).1
        suffices h : σ ω₁ (N.act j) = σ ω₂ (N.act j) from ⟨hj', by rw [e₁, e₂, hj', h]⟩
        refine hbefore _ (min_lt_iff.mpr ?_)
        rcases hj with hj | hj
        · exact .inl ((lt_add_of_pos_right _ p₁).trans_le (e₁ ▸ hj.le))
        · exact .inr ((lt_add_of_pos_right _ p₂).trans_le (e₂ ▸ hj.le))
      ext ⟨j, d⟩
      rw [hp.viable.mem_history h₁, hp.viable.mem_history h₂]
      constructor
      · rintro ⟨a, b⟩
        obtain ⟨c, e⟩ := key j (.inl a)
        exact ⟨e ▸ a, c ▸ b⟩
      · rintro ⟨a, b⟩
        obtain ⟨c, e⟩ := key j (.inr a)
        exact ⟨e ▸ a, c ▸ b⟩
    rcases min_choice (σ ω₁ z) (σ ω₂ z) with hm | hm
    · rw [hm] at hist
      exact hzne (hp.dynamic ω₁ ω₂ h₁ h₂ z hc hist)
    · rw [hm] at hist
      exact hzne (hp.dynamic ω₂ ω₁ h₂ h₁ z hc hist.symm).symm

/-- **Agreement.** In a viable dynamic strategy, two situations that differ only in links not known
to have ended at `t` give the same time to an executable time-point executed by `t` in one. -/
theorem IsDynamic.eq_of_not_seen [Finite V] (hd : N.IsDynamic σ r) (hN : N.WellFormed)
    (hv : N.IsViable σ) {ω₁ ω₂ : K → G} (h₁ : N.IsSituation ω₁) (h₂ : N.IsSituation ω₂) {t : G}
    (hdiff : ∀ j, ω₁ j ≠ ω₂ j → ¬ r.Seen (σ ω₁ (N.tgt j)) t ∧ ¬ r.Seen (σ ω₂ (N.tgt j)) t)
    {x : V} (hx : σ ω₁ x ≤ t) (hc : ¬ N.IsContingent x) : σ ω₁ x = σ ω₂ x :=
  Plays.agree ⟨hN, hv, hd⟩ h₁ h₂ hdiff ((min_le_left _ _).trans hx) fun j hj => absurd ⟨j, hj⟩ hc

/-- Changing the duration of one link does not move its activation. -/
private theorem Plays.act_update [Finite V] [DecidableEq K] (hp : N.Plays σ r) {ω : K → G}
    (h : N.IsSituation ω) (k : K) {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k) :
    σ (Function.update ω k v) (N.act k) = σ ω (N.act k) := by
  have h' := isSituation_update h k hv
  have e := hp.viable.follows ω h k
  have e' := hp.viable.follows _ h' k
  rw [Function.update_self] at e'
  have p := (hp.wf.lower_pos k).trans_le (h k).1
  have p' := (hp.wf.lower_pos k).trans_le hv.1
  refine (hp.agree h h' (t := min (σ ω (N.act k)) (σ (Function.update ω k v) (N.act k)))
    ?_ ?_ ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    exact ⟨fun h => absurd ((h.le.trans (min_le_left _ _)).trans_lt (lt_add_of_pos_right _ p))
      (e ▸ lt_irrefl _), fun h => absurd ((h.le.trans (min_le_right _ _)).trans_lt
        (lt_add_of_pos_right _ p')) (e' ▸ lt_irrefl _)⟩
  · exact le_rfl
  · intro j hj
    have hjk : j ≠ k := by
      rintro rfl
      rw [hj] at e
      exact absurd e (lt_add_of_pos_right _ p).ne
    exact (Function.update_of_ne hjk _ _).symm

/-- A time-point executed before the end of a link is known does not move when only the duration of
that link changes. -/
private theorem Plays.agree_update [Finite V] [DecidableEq K] (hp : N.Plays σ r) {ω : K → G}
    (h : N.IsSituation ω) (k : K) {v : G} (hv : N.lower k ≤ v ∧ v ≤ N.upper k)
    {t : G} (ht : ¬ r.Seen (σ ω (N.act k) + ω k) t) (ht' : ¬ r.Seen (σ ω (N.act k) + v) t)
    {x : V} (hx : min (σ ω x) (σ (Function.update ω k v) x) ≤ t) (hne : N.tgt k ≠ x) :
    σ (Function.update ω k v) x = σ ω x := by
  have h' := isSituation_update h k hv
  refine (hp.agree h h' ?_ hx ?_).symm
  · intro j hj
    obtain rfl : j = k := by
      by_contra hjk
      exact hj (Function.update_of_ne hjk _ _).symm
    refine ⟨by rw [hp.viable.follows ω h j]; exact ht, ?_⟩
    rw [hp.viable.follows _ h' j, hp.act_update h j hv, Function.update_self]
    exact ht'
  · rintro j rfl
    exact (Function.update_of_ne (fun e => hne (congrArg N.tgt e.symm)) _ _).symm

/-- **The wait.** If the end of a link is always within `u` of `d`, then `d` waits for
`upper - u` after the activation or for the end of the link. -/
private theorem Plays.wait [Finite V] (hp : N.Plays σ r) (k : K) {d : V} {u : G}
    (hord : ∀ ω, N.IsSituation ω → σ ω (N.tgt k) ≤ σ ω d + u)
    {ω : K → G} (h : N.IsSituation ω) :
    σ ω (N.act k) ≤ σ ω d + u - N.upper k ∨ σ ω (N.tgt k) ≤ σ ω d := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfar, hlt⟩ := hcon
  have hv : N.lower k ≤ N.upper k ∧ N.upper k ≤ N.upper k := ⟨hp.wf.lower_le_upper k, le_rfl⟩
  have h' := isSituation_update h k hv
  have e := hp.viable.follows ω h k
  have e' := hp.viable.follows _ h' k
  have hd : σ (Function.update ω k (N.upper k)) d = σ ω d :=
    hp.agree_update h k hv (t := σ ω d) (fun hs => absurd hs.le (e ▸ hlt).not_ge)
      (fun hs => absurd (hs.mono (by have := (h k).2; gcongr) le_rfl).le (e ▸ hlt).not_ge)
      (min_le_left _ _)
      (fun hc => absurd (hc ▸ hlt) (lt_irrefl _))
  have := hord _ h'
  rw [e', hp.act_update h k hv, Function.update_self, hd] at this
  grind

/-- What an edge says of a strategy. An upper-case edge `d → A` of length `w` for the link from
`A` to `C` with upper bound `y` is read as `C ≤ d + w + y`; the wait follows by `Plays.wait`. -/
private def Holds (N : STNU V K G) (σ : (K → G) → V → G) (e : Edge V K G) : Prop :=
  match e.label with
  | .ordinary => ∀ ω, N.IsSituation ω → σ ω e.dst ≤ σ ω e.src + e.weight
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = N.lower k
  | .upper k => e.dst = N.act k ∧ ∀ ω, N.IsSituation ω →
      σ ω (N.tgt k) ≤ σ ω e.src + e.weight + N.upper k

omit [IsOrderedAddMonoid G] in
private theorem Plays.holds_of_hasEdge (hp : N.Plays σ r) {e : Edge V K G} (h : N.HasEdge e) :
    N.Holds σ e := by
  cases h with
  | @requirement i j w h =>
    intro ω hω
    have := hp.viable.meets ω hω i j
    rw [h] at this
    exact_mod_cast this
  | lower k => exact ⟨rfl, rfl, rfl⟩
  | upper k => exact ⟨rfl, fun ω _ => by simp⟩

/-- **Every rule is sound.** -/
private theorem Plays.holds_of_rule [Finite V] (hp : N.Plays σ r) {es : List (Edge V K G)}
    {e : Edge V K G} (h : N.Rule r es e) (hes : ∀ e ∈ es, N.Holds σ e) : N.Holds σ e := by
  classical
  have hv k : N.lower k ≤ N.lower k ∧ N.lower k ≤ N.upper k := ⟨le_rfl, hp.wf.lower_le_upper k⟩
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
    have h' := isSituation_update h k (hv k)
    have := h2 _ h'
    simp only at this ⊢
    rw [hp.viable.follows _ h' k, hp.act_update h k (hv k), Function.update_self] at this
    have hs := hw.not_seen this
    have hne : N.tgt k ≠ f := by
      rintro rfl
      cases r with
      | delayed => exact hf rfl rfl
      | instantaneous =>
        have := h2 _ h'
        simp only [Reaction.Guard] at this hw
        grind
    rw [hp.agree_update h k (hv k) (fun h' => hs (h'.mono (by have := (h k).1; gcongr) le_rfl)) hs
      (min_le_right _ _) hne] at this
    grind
  | crossCase a c f v w k j hw hj hf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨⟨ha, hc, hx⟩, hg, h2⟩ := hes
    simp only at ha hc hx hg
    subst ha hc hx hg
    refine ⟨rfl, fun ω h => ?_⟩
    have hjk : j ≠ k := fun e => hj (e ▸ rfl)
    have h' := isSituation_update h k (hv k)
    have hC := hp.viable.follows _ h' k
    rw [hp.act_update h k (hv k), Function.update_self] at hC
    have e := hp.viable.follows ω h j
    have e' := hp.viable.follows _ h' j
    rw [Function.update_of_ne hjk] at e'
    have hωj := (hp.wf.lower_pos j).trans_le (h j).1
    have hwait := hp.wait j (d := N.tgt k) (u := w + N.upper j)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h'
    have hA : σ (Function.update ω k (N.lower k)) (N.act j) = σ ω (N.act j) := by
      have hs : ¬ r.Seen (σ ω (N.act k) + N.lower k)
          (σ (Function.update ω k (N.lower k)) (N.act j)) := by
        rcases hwait with hwait | hwait
        · exact hw.not_seen (by grind)
        · exact fun hs => absurd hs.le (by grind)
      refine hp.agree_update h k (hv k) (fun h' => hs (h'.mono (by have := (h k).1; gcongr) le_rfl))
        hs (min_le_right _ _) ?_
      intro hc
      cases r with
      | delayed => exact hf rfl hc
      | instantaneous =>
        rw [← hc] at hs
        exact hs (by rw [hC]; exact le_rfl)
    have := h2 _ h'
    simp only at this ⊢
    grind
  | labelRemoval d a z k hz =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hes
    obtain ⟨ha, h2⟩ := hes
    simp only at ha
    subst ha
    intro ω h
    have e := hp.viable.follows ω h k
    have := (h k).1
    simp only
    rcases hp.wait k (d := d) (u := z + N.upper k)
      (fun ω hω => by have := h2 ω hω; simp only at this; grind) h with hw | hw <;> grind

/-- A path all of whose edges hold, none of them lower-case, bounds the schedule in which every
link takes its greatest duration. -/
private theorem Plays.le_of_isWalk (hp : N.Plays σ r) {v : V} : ∀ {es : List (Edge V K G)} {u : V},
    (edgeGraph V K G).IsWalk (fun e => N.Holds σ e ∧ ∀ k, e.label ≠ .lower k) u v es →
      σ N.upper v ≤ σ N.upper u + (edgeGraph V K G).walkWeight es
  | [], u, h => by
    obtain rfl : u = v := h
    simp
  | ⟨s, l, w, d⟩ :: es, u, ⟨hs, ⟨he, hl⟩, h⟩ => by
    have hω : N.IsSituation N.upper := fun k => ⟨hp.wf.lower_le_upper k, le_rfl⟩
    have ih := hp.le_of_isWalk h
    obtain rfl : s = u := hs
    have hd : σ N.upper d ≤ σ N.upper s + w := by
      cases l with
      | ordinary => exact he _ hω
      | lower k => exact absurd rfl (hl k)
      | upper k =>
        obtain ⟨hd, hk⟩ := he
        simp only at hd
        subst hd
        have := hk _ hω
        rw [hp.viable.follows _ hω k] at this
        simpa using this
    rw [ArcGraph.walkWeight_cons]
    simp only [edgeGraph] at ih ⊢
    grind

/-- **A semi-reducible negative loop rules out dynamic controllability**
([Hunsberger2016][Hunsberger2016], Theorem 4, for delayed reaction). -/
theorem not_isDynamicallyControllable_of_hasSRNLoop [Finite V] (hN : N.WellFormed)
    (h : N.HasSRNLoop r) : ¬ N.IsDynamicallyControllable r := by
  rintro ⟨σ, hv, hd⟩
  have hp : N.Plays σ r := ⟨hN, hv, hd⟩
  obtain ⟨u, es, hw, ⟨es', hes', hl⟩, hneg⟩ := h
  have key : (edgeGraph V K G).IsWalk (fun _ => True) u u es' ∧
      (edgeGraph V K G).walkWeight es' = (edgeGraph V K G).walkWeight es ∧
      ∀ e ∈ es', N.Holds σ e := by
    clear hl
    induction hes' with
    | refl =>
      exact ⟨hw.mono fun _ _ => trivial, rfl, fun e he => hp.holds_of_hasEdge (hw.mem e he)⟩
    | tail _ ht ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have := ht.isWalk i1
      exact ⟨this.1, this.2.trans i2, ht.forall_mem hp.holds_of_rule i3⟩
  have := hp.le_of_isWalk (key.1.mono fun e he => ⟨key.2.2 e he, hl e he⟩)
  rw [key.2.1] at this
  exact absurd this (not_le.mpr (add_lt_of_neg_right _ hneg))

end Cslib.Algorithms.TemporalNetworks.STNU
