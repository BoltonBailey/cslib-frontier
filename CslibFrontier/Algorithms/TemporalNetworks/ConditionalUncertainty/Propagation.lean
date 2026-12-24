/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation
public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import Mathlib.Tactic.Abel

/-!
# Constraint propagation for conditional temporal networks with uncertain durations

A conditional network with uncertain durations (`ConditionalUncertainty.Basic`) can be checked
without turning the durations into observations first. `CSTNU.Bound` has rules that derive lower
bounds for the times. Such a bound holds under a q-label, as in `Conditional.Propagation`, and as
long as the links in a set can still take their greatest durations. The rules give a contradiction
exactly when there is no viable dynamic strategy (`CSTNU.isDynamicallyControllable_iff`).

## Proof

Both directions compare the rules with those for the converted network
(`ConditionalUncertainty.Reduction`), where a new observation tells whether a link takes its least
duration.

*Soundness.* A viable dynamic strategy of the converted network meets every bound that is derived
here, if the links in the set are those whose new proposition is false. Each rule is one or two
steps with `CSTN.Respects`. For `zLr` these use that the new observation comes exactly the least
duration after the start.

*Completeness.* Every bound of the converted network is matched by one here that is at least as good
(`found`). A bound for a new observation is matched by one for the start of its link. In the
converted network a link also has an ordinary constraint, that it takes at most its greatest
duration, for which there is no rule here. It is not needed: a bound that depends on the greatest
duration of a link also holds without this, if it is lowered by the difference of the two durations
(`Bound.erase`). For this, `zLr` is applied until nothing is left to gain, and here the group has to
be Archimedean.

## Relation to the source

The rules are those of Table 3 of Hunsberger and Posenato [HunsbergerPosenato2018Complete]
(p. 14:9), and `isDynamicallyControllable_iff` corresponds to Theorem 24 (pp. 14:12 to 14:14) and
the soundness of the rules (Lemmas 21 to 23, pp. 14:10 to 14:12, for `zLc/Cc`, `z!` and `zLr`). The
proof is not from the source, which sketches the one of completeness.

* The source writes a lower bound `d` for `x` as an edge from `x` to the time-point at `0` with the
  value `-d`, and the set of links as upper-case letters. The rules here only have such edges, as in
  the source.
* `zLp/Nc/Uc` is one rule in the source. Here `horizon` is its case for the constraint that a
  time-point comes by the horizon, which the source adds to the network, and `lp` the others.
* The source uses `zLp/Nc/Uc`, `zLc/Cc` and `z!` only if the new bound is positive. Here they have
  no such condition. This makes no difference to a contradiction: a bound that is not positive is
  never better than that of `init`.
* `init`, that no time is negative, is part of the initial network in the source.
* The result here is for each horizon. For times without a given one, see
  `isDynamicallyControllable_iff_exists`. The source uses `M * n`, for the number `n` of time-points
  and the largest absolute value `M` of a negative edge, and does not prove that it is enough for
  networks with uncertain durations. Here it is `(n + m - 1) • M`, for the number `m` of links.
* For two time-points and a label there is one bound. Strategies are as described in
  `ConditionalUncertainty.Basic`, and least durations are positive.
* The source has real times. Here they lie in a linearly ordered commutative group, which for
  completeness is Archimedean.
* There is no claim about running times.

## Main definitions

* `CSTNU.Bound`: the bounds that the rules derive.
* `CSTNU.HasContradiction`: the rules derive that `0` is positive.

## Main results

* `CSTNU.isDynamicallyControllable_iff`: the rules are sound and complete.
* `CSTNU.IsDynamicallyControllable.not_hasContradiction`: they are sound, also if the group is not
  Archimedean.
* `CSTNU.isDynamicallyControllable_iff_exists`: a horizon that is long enough.
* `CSTNU.Bound.le_horizon`: without a contradiction, no bound is above the horizon.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open CSTN (QLit)

namespace CSTNU

variable {V P K G : Type*}

section Rules

variable [AddCommGroup G] [LinearOrder G] [DecidableEq P] [DecidableEq K]

/-- `N.Bound h x a A d` if the rules derive that `x` comes at `d` or later, under the q-label `a`
and as long as the links in `A` can still take their greatest durations. -/
inductive Bound (N : CSTNU V P K G) (h : G) : V → (P → QLit) → Finset K → G → Prop
  /-- No time is negative. -/
  | init (x) : N.Bound h x (fun _ => .none) ∅ 0
  /-- The rule `zLp/Nc/Uc` for the constraint that `x` comes at `h` or earlier. -/
  | horizon {x} {l : P → Option Bool} {A d} (hb : N.Bound h x (fun p => .ofOption (l p)) A d) :
      N.Bound h N.zero (fun p => .ofOption (l p)) A (d - h)
  /-- The rule `zLp/Nc/Uc`: `x` comes at most `w` before `y`. The labels `l` and `m` do not
  contradict each other, and `k` is their conjunction. -/
  | lp {x y} {l m k : P → Option Bool} {A w d} (hc : N.con x y l = (w : G))
      (hb : N.Bound h y (fun p => .ofOption (m p)) A d) (hk : ∀ p, k p = (l p).or (m p))
      (hlm : ∀ p b c, l p = some b → m p = some c → b = c) :
      N.Bound h x (fun p => .ofOption (k p)) A (d - w)
  /-- The rule `zLc/Cc`: a link can take its least duration, so it has to start this long before a
  bound for its end. -/
  | lower {k} {l : P → Option Bool} {A d} (hk : k ∉ A)
      (hb : N.Bound h (N.tgt k) (fun p => .ofOption (l p)) A d) :
      N.Bound h (N.act k) (fun p => .ofOption (l p)) A (d - N.lower k)
  /-- The rule `z!`: a link that takes its greatest duration ends this long after a bound for its
  start. -/
  | upper {k} {l : P → Option Bool} {A d}
      (hb : N.Bound h (N.act k) (fun p => .ofOption (l p)) A d) :
      N.Bound h (N.tgt k) (fun p => .ofOption (l p)) (insert k A) (d + N.upper k)
  /-- The rule `zLr`: a bound for `y` that needs the greatest duration of `k` only holds until the
  link ends, which is not before its least duration has passed. -/
  | removal {k y} {a b : P → QLit} {A B d e} (hA : k ∉ A) (hB : k ∉ B)
      (h₁ : N.Bound h y a (insert k A) d) (h₂ : N.Bound h (N.act k) b B e) :
      N.Bound h y (fun p => (a p).star (b p)) (A ∪ B) (min d (e + N.lower k))
  /-- The rule `zqR0`: a positive bound for an observation cannot depend on its own result. -/
  | r0 {p} {a : P → QLit} {A d} (hd : 0 < d) (hb : N.Bound h (N.obs p) a A d) :
      N.Bound h (N.obs p) (Function.update a p .none) A d
  /-- The rule `zqR3*`: before `p` is observed, a bound for `y` cannot depend on it. -/
  | r3 {p y} {a b : P → QLit} {A B d e} (hd : 0 < d) (ha : a p = .none) (hp : b p ≠ .none)
      (h₁ : N.Bound h (N.obs p) a A d) (h₂ : N.Bound h y b B e) :
      N.Bound h y (fun q => (a q).star (Function.update b p .none q)) (A ∪ B) (min d e)

/-- The rules derive a positive lower bound for the time-point at `0`, under a label without
`unknown`. In the source this is a negative loop with a consistent label. -/
@[expose] def HasContradiction (N : CSTNU V P K G) (h : G) : Prop :=
  ∃ (l : P → Option Bool) (A : Finset K) (d : G), 0 < d ∧
    N.Bound h N.zero (fun p => .ofOption (l p)) A d

end Rules

/-! ### Comparing labels -/

/-- An entry that asks for less. -/
private def Weaker (u v : QLit) : Prop := u = .none ∨ v = .unknown ∨ u = v

private instance (u v : QLit) : Decidable (Weaker u v) := inferInstanceAs (Decidable (_ ∨ _))

private theorem Weaker.rfl {u : QLit} : Weaker u u := .inr (.inr (Eq.refl u))

private theorem Weaker.none {u : QLit} : Weaker .none u := .inl (Eq.refl _)

private theorem Weaker.trans {u v w : QLit} (h₁ : Weaker u v) (h₂ : Weaker v w) : Weaker u w := by
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> rcases w with _ | _ | _ <;>
    simp_all [Weaker]

private theorem Weaker.star {u v w : QLit} (h₁ : Weaker u w) (h₂ : Weaker v w) :
    Weaker (u.star v) w := by
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> rcases w with _ | _ | _ <;>
    simp_all [Weaker, QLit.star]

private theorem weaker_star_left (u v : QLit) : Weaker u (u.star v) := by
  rcases u with _ | (_ | _) | _ <;> rcases v with _ | (_ | _) | _ <;> decide +revert

private theorem weaker_star_right (u v : QLit) : Weaker v (u.star v) := by
  rcases u with _ | (_ | _) | _ <;> rcases v with _ | (_ | _) | _ <;> decide +revert

/-- What asks for less than a label is a label. -/
private theorem exists_label {ι : Type*} {a : ι → QLit} {l : ι → Option Bool}
    (h : ∀ i, Weaker (a i) (.ofOption (l i))) :
    ∃ m : ι → Option Bool, a = (fun i => .ofOption (m i)) ∧ ∀ i b, m i = some b → l i = some b := by
  have : ∀ i, ∃ m : Option Bool, a i = .ofOption m ∧ ∀ b, m = some b → l i = some b := fun i => by
    rcases h i with h | h | h
    · exact ⟨none, h, by simp⟩
    · cases hl : l i <;> simp [hl, QLit.ofOption] at h
    · exact ⟨l i, h, fun _ => id⟩
  choose m h₁ h₂ using this
  exact ⟨m, funext h₁, h₂⟩

section

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq P] [DecidableEq K]
variable {N : CSTNU V P K G} {h : G}

/-- A bound that is at least as good is derived. -/
private def Dom (N : CSTNU V P K G) (h : G) (x : V) (a : P → QLit) (A : Finset K) (d : G) : Prop :=
  ∃ b B e, d ≤ e ∧ (∀ p, Weaker (b p) (a p)) ∧ B ⊆ A ∧ N.Bound h x b B e

omit [IsOrderedAddMonoid G] in
private theorem Dom.of_nonpos {x : V} {a : P → QLit} {A : Finset K} {d : G} (hd : d ≤ 0) :
    N.Dom h x a A d :=
  ⟨_, _, _, hd, fun _ => .none, Finset.empty_subset _, .init x⟩

omit [IsOrderedAddMonoid G] in
private theorem Dom.mono {x : V} {a b : P → QLit} {A B : Finset K} {d e : G}
    (hc : N.Dom h x a A d) (hab : ∀ p, Weaker (a p) (b p)) (hAB : A ⊆ B) (he : e ≤ d) :
    N.Dom h x b B e := by
  obtain ⟨c, C, f, h₁, h₂, h₃, h₄⟩ := hc
  exact ⟨c, C, f, he.trans h₁, fun p => (h₂ p).trans (hab p), h₃.trans hAB, h₄⟩

omit [IsOrderedAddMonoid G] in
private theorem Bound.dom {x : V} {a : P → QLit} {A : Finset K} {d : G} (hb : N.Bound h x a A d) :
    N.Dom h x a A d :=
  ⟨a, A, d, le_rfl, fun _ => .rfl, subset_rfl, hb⟩

private theorem Dom.horizon {x : V} {l : P → Option Bool} {A : Finset K} {d : G}
    (hc : N.Dom h x (fun p => .ofOption (l p)) A d) :
    N.Dom h N.zero (fun p => .ofOption (l p)) A (d - h) := by
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  obtain ⟨m, rfl, -⟩ := exists_label h₂
  exact ⟨_, B, _, sub_le_sub_right h₁ h, h₂, h₃, h₄.horizon⟩

private theorem Dom.lp {x y : V} {l m k : P → Option Bool} {A : Finset K} {w d : G}
    (hw : N.con x y l = (w : G)) (hc : N.Dom h y (fun p => .ofOption (m p)) A d)
    (hk : ∀ p, k p = (l p).or (m p)) (hlm : ∀ p b c, l p = some b → m p = some c → b = c) :
    N.Dom h x (fun p => .ofOption (k p)) A (d - w) := by
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  obtain ⟨m', rfl, hm⟩ := exists_label h₂
  refine ⟨_, B, _, sub_le_sub_right h₁ w, fun p => ?_, h₃,
    .lp hw h₄ (fun _ => rfl) fun p b c hb hc => hlm p b c hb (hm p c hc)⟩
  simp only [hk]
  cases hl : l p with
  | some b => exact .rfl
  | none => simpa using h₂ p

private theorem Dom.lower {k : K} {l : P → Option Bool} {A : Finset K} {d : G} (hk : k ∉ A)
    (hc : N.Dom h (N.tgt k) (fun p => .ofOption (l p)) A d) :
    N.Dom h (N.act k) (fun p => .ofOption (l p)) A (d - N.lower k) := by
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  obtain ⟨m, rfl, -⟩ := exists_label h₂
  exact ⟨_, B, _, sub_le_sub_right h₁ _, h₂, h₃, .lower (fun h => hk (h₃ h)) h₄⟩

private theorem Dom.upper {k : K} {l : P → Option Bool} {A : Finset K} {d : G}
    (hc : N.Dom h (N.act k) (fun p => .ofOption (l p)) A d) :
    N.Dom h (N.tgt k) (fun p => .ofOption (l p)) (insert k A) (d + N.upper k) := by
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  obtain ⟨m, rfl, -⟩ := exists_label h₂
  exact ⟨_, _, _, add_le_add_left h₁ _, h₂, Finset.insert_subset_insert k h₃, .upper h₄⟩

private theorem Dom.removal {k : K} {y : V} {a b : P → QLit} {A B : Finset K} {d e : G}
    (hB : k ∉ B) (h₁ : N.Dom h y a (insert k A) d) (h₂ : N.Dom h (N.act k) b B e) :
    N.Dom h y (fun p => (a p).star (b p)) (A ∪ B) (min d (e + N.lower k)) := by
  obtain ⟨a', A', d', h₁, h₂', h₃, h₄⟩ := h₁
  obtain ⟨b', B', e', g₁, g₂, g₃, g₄⟩ := h₂
  by_cases hk : k ∈ A'
  · rw [← Finset.insert_erase hk] at h₄
    refine ⟨_, _, _, min_le_min h₁ (add_le_add_left g₁ _), fun p =>
      ((h₂' p).trans (weaker_star_left _ _)).star ((g₂ p).trans (weaker_star_right _ _)),
      Finset.union_subset_union ?_ g₃,
      .removal (Finset.notMem_erase k A') (fun h => hB (g₃ h)) h₄ g₄⟩
    exact (Finset.erase_subset_erase k h₃).trans (Finset.erase_insert_subset k A)
  · refine ⟨a', A', d', (min_le_left _ _).trans h₁, fun p => (h₂' p).trans (weaker_star_left _ _),
      fun j hj => Finset.mem_union_left _ ?_, h₄⟩
    exact (Finset.mem_insert.mp (h₃ hj)).resolve_left fun h => hk (h ▸ hj)

omit [IsOrderedAddMonoid G] in
private theorem Dom.r0 {p : P} {a : P → QLit} {A : Finset K} {d : G}
    (hc : N.Dom h (N.obs p) a A d) : N.Dom h (N.obs p) (Function.update a p .none) A d := by
  rcases le_or_gt d 0 with hd | hd
  · exact .of_nonpos hd
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  refine ⟨_, B, e, h₁, fun q => ?_, h₃, .r0 (hd.trans_le h₁) h₄⟩
  by_cases hq : q = p
  · subst hq; simpa using Weaker.none
  · simpa [hq] using h₂ q

omit [IsOrderedAddMonoid G] in
private theorem Dom.r3 {p : P} {y : V} {a b : P → QLit} {A B : Finset K} {d e : G}
    (ha : a p = .none) (h₁ : N.Dom h (N.obs p) a A d) (h₂ : N.Dom h y b B e) :
    N.Dom h y (fun q => (a q).star (Function.update b p .none q)) (A ∪ B) (min d e) := by
  rcases le_or_gt d 0 with hd | hd
  · exact .of_nonpos ((min_le_left _ _).trans hd)
  obtain ⟨a', A', d', h₁, h₂', h₃, h₄⟩ := h₁
  obtain ⟨b', B', e', g₁, g₂, g₃, g₄⟩ := h₂
  have hu : ∀ q, Weaker (Function.update b' p .none q) (Function.update b p .none q) := fun q => by
    by_cases hq : q = p
    · subst hq; simpa using Weaker.none
    · simpa [hq] using g₂ q
  by_cases hp : b' p = .none
  · refine ⟨b', B', e', (min_le_right _ _).trans g₁, fun q => ?_,
      g₃.trans Finset.subset_union_right, g₄⟩
    have := hu q
    rw [← hp, Function.update_eq_self] at this
    exact this.trans (hp ▸ weaker_star_right _ _)
  · have ha' : a' p = .none := by simpa [Weaker, ha] using h₂' p
    exact ⟨_, _, _, min_le_min h₁ g₁, fun q =>
      ((h₂' q).trans (weaker_star_left _ _)).star ((hu q).trans (weaker_star_right _ _)),
      Finset.union_subset_union h₃ g₃, .r3 (hd.trans_le h₁) ha' hp h₄ g₄⟩

/-! ### Bounds that do not need a greatest duration -/

/-- A bound for the start of a link does not need its greatest duration. -/
private theorem Dom.act_erase [Archimedean G] (hN : N.WellFormed) {k : K} {a : P → QLit}
    {A : Finset K} {d : G} (hc : N.Dom h (N.act k) a A d) :
    N.Dom h (N.act k) a (A.erase k) d := by
  obtain ⟨n, hn⟩ := Archimedean.arch d (hN.lower_pos k)
  suffices ∀ n : ℕ, N.Dom h (N.act k) a (A.erase k) (min d (n • N.lower k)) from
    (this n).mono (fun _ => .rfl) subset_rfl (le_min le_rfl hn)
  intro n
  induction n with
  | zero => exact .of_nonpos (by simp)
  | succ n ih =>
    have := (hc.mono (fun _ => .rfl) (Finset.subset_insert_iff.mpr subset_rfl) le_rfl).removal
      (Finset.notMem_erase k A) ih
    refine this.mono (fun p => Weaker.rfl.star .rfl) (Finset.union_subset subset_rfl subset_rfl) ?_
    refine le_min (min_le_left _ _) ?_
    rw [← min_add_add_right, ← succ_nsmul]
    exact min_le_min (le_add_of_nonneg_right (hN.lower_pos k).le) le_rfl

/-- If a link starts at `d` or later, it ends at least its least duration after that. -/
private theorem Dom.tgt [Archimedean G] (hN : N.WellFormed) {k : K} {l : P → Option Bool}
    {A : Finset K} {d : G} (hc : N.Dom h (N.act k) (fun p => .ofOption (l p)) A d) :
    N.Dom h (N.tgt k) (fun p => .ofOption (l p)) (A.erase k) (d + N.lower k) := by
  have h₁ := hc.act_erase hN
  refine (h₁.upper.removal (Finset.notMem_erase k A) h₁).mono (fun p => Weaker.rfl.star .rfl)
    (Finset.union_subset subset_rfl subset_rfl) (le_min ?_ le_rfl)
  exact add_le_add_right (hN.lower_le_upper k) d

/-- **A bound that needs the greatest duration of a link** also holds without it, if it is lowered
by the difference between the greatest and the least duration. -/
private theorem Bound.erase [Archimedean G] (hN : N.WellFormed) (k : K) {x : V} {a : P → QLit}
    {A : Finset K} {d : G} (hb : N.Bound h x a A d) :
    N.Dom h x a (A.erase k) (d - (N.upper k - N.lower k)) := by
  have hs : 0 ≤ N.upper k - N.lower k := sub_nonneg.mpr (hN.lower_le_upper k)
  generalize hr : N.upper k - N.lower k = r at hs
  induction hb with
  | init x => exact .of_nonpos (sub_nonpos.mpr hs)
  | horizon _ ih => exact ih.horizon.mono (fun _ => .rfl) subset_rfl (sub_right_comm _ _ _).le
  | lp hc _ hk hlm ih =>
    exact (ih.lp hc hk hlm).mono (fun _ => .rfl) subset_rfl (sub_right_comm _ _ _).le
  | lower hj _ ih =>
    exact (ih.lower fun h => hj (Finset.mem_of_mem_erase h)).mono (fun _ => .rfl) subset_rfl
      (sub_right_comm _ _ _).le
  | @upper j l A d hb ih =>
    by_cases hj : j = k
    · subst hj
      refine (hb.dom.tgt hN).mono (fun _ => .rfl)
        (Finset.erase_subset_erase _ (Finset.subset_insert _ _)) (le_of_eq ?_)
      rw [← hr]; abel
    · refine ih.upper.mono (fun _ => .rfl) (Finset.erase_insert_of_ne hj).ge (le_of_eq ?_)
      abel
  | @removal j y a b A B d e hA hB h₁ h₂ ih₁ ih₂ =>
    by_cases hj : j = k
    · subst hj
      refine (h₁.removal hA hB h₂).dom.mono (fun _ => .rfl) ?_ (sub_le_self _ hs)
      exact (Finset.erase_eq_of_notMem (by simp [hA, hB])).ge
    · rw [Finset.erase_insert_of_ne hj] at ih₁
      refine (ih₁.removal (fun h => hB (Finset.mem_of_mem_erase h)) ih₂).mono (fun _ => .rfl)
        (Finset.erase_union_distrib _ _ _).ge (le_of_eq ?_)
      rw [sub_eq_add_neg, ← min_add_add_right, ← sub_eq_add_neg, ← sub_eq_add_neg,
        add_sub_right_comm]
  | r0 _ _ ih => exact ih.r0
  | r3 _ ha _ _ _ ih₁ ih₂ =>
    exact (ih₁.r3 ha ih₂).mono (fun _ => .rfl) (Finset.erase_union_distrib _ _ _).ge
      (by simp only [sub_eq_add_neg, min_add_add_right, le_refl])

private theorem Dom.erase [Archimedean G] (hN : N.WellFormed) (k : K) {x : V} {a : P → QLit}
    {A : Finset K} {d : G} (hc : N.Dom h x a A d) :
    N.Dom h x a (A.erase k) (d - (N.upper k - N.lower k)) := by
  obtain ⟨b, B, e, h₁, h₂, h₃, h₄⟩ := hc
  exact (h₄.erase hN k).mono h₂ (Finset.erase_subset_erase k h₃) (sub_le_sub_right h₁ _)

end

/-! ### The converted network -/

section Convert

variable [AddCommGroup G] [LinearOrder G]
variable [DecidableEq V] [DecidableEq K] [Fintype P] [Fintype K]
variable {N : CSTNU V P K G} {h : G}

private theorem con_true (k : K) :
    N.toConditional.con (.inr k) (.inl (N.tgt k)) (onlyLabel k true) = ((0 : G) : WithTop G) := by
  have : ¬ ∀ p : P ⊕ K, onlyLabel k true p = none := fun h => by
    simpa [onlyLabel] using h (.inr k)
  simp only [toConditional]
  rw [ite_eq_right this, ite_eq_left (by simp), WithTop.coe_zero]

private theorem con_false (k : K) :
    N.toConditional.con (.inl (N.tgt k)) (.inr k) (onlyLabel k false) =
      ((N.lower k - N.upper k : G) : WithTop G) := by
  have : ¬ ∀ p : P ⊕ K, onlyLabel k false p = none := fun h => by
    simpa [onlyLabel] using h (.inr k)
  simp only [toConditional]
  rw [ite_eq_right this, ite_eq_left (by simp)]

section Soundness

variable [IsOrderedAddMonoid G] {σ : CSTN.Strategy (V ⊕ K) (P ⊕ K) G}

/-- The label `a`, and that the links in `A` take their greatest durations. -/
private def withUpper (a : P → QLit) (A : Finset K) : P ⊕ K → QLit :=
  Sum.elim a fun k => if k ∈ A then .is false else .none

/-- The same for a label without `unknown`. -/
private def labelUpper (l : P → Option Bool) (A : Finset K) : P ⊕ K → Option Bool :=
  Sum.elim l fun k => if k ∈ A then some false else none

omit [Fintype P] [Fintype K] in
private theorem withUpper_ofOption (l : P → Option Bool) (A : Finset K) :
    withUpper (fun p => .ofOption (l p)) A = fun p => .ofOption (labelUpper l A p) := by
  funext p
  rcases p with p | k
  · rfl
  · by_cases hk : k ∈ A <;> simp [withUpper, labelUpper, hk, QLit.ofOption]

private theorem star_comm (u v : QLit) : u.star v = v.star u := by
  rcases u with _ | (_ | _) | _ <;> rcases v with _ | (_ | _) | _ <;> decide

/-- The new observation comes the least duration after the start of its link. -/
private theorem respects_obs (hN : N.WellFormed) (hM : Function.Injective N.toConditional.obs)
    (hv : N.toConditional.IsViable h σ) (hσ : N.toConditional.IsDynamic σ) {k : K}
    {a : P ⊕ K → QLit} {d : G} (hr : N.toConditional.Respects σ (.inl (N.act k)) a d) :
    N.toConditional.Respects σ (.inr k) a (d + N.lower k) := by
  intro s
  have h₁ : σ.time s (.inl (N.act k)) ≤ σ.time s (.inr k) + -N.lower k := by
    have := hv.meets s (.inr k) (.inl (N.act k)) (fun _ => none) (by simp [CSTN.Sat])
    simp only [toConditional, implies_true, ite_true] at this
    exact_mod_cast this.trans (add_le_add_right inf_le_left _)
  rw [← sub_eq_add_neg, le_sub_iff_add_le] at h₁
  refine (hr s).imp (fun h => (add_le_add_left h _).trans h₁) ?_
  rintro ⟨p, h₂, h₃, h₄, -⟩
  have hlt : σ.time s (N.toConditional.obs p) < σ.time s (N.toConditional.obs (.inr k)) :=
    h₄.trans_lt ((lt_add_of_pos_right _ (hN.lower_pos k)).trans_le h₁)
  refine ⟨p, h₂, h₃, hlt.le, ?_⟩
  have := CSTN.pos_obs (σ := σ) hM s (.inr k)
  rw [show N.toConditional.obs (.inr k) = .inr k from rfl] at this
  rw [this]
  exact_mod_cast hσ.coherent s p (.inr k) hlt

/-- Every derived bound holds in the converted network. -/
private theorem Bound.respects [DecidableEq P] (hN : N.WellFormed)
    (hv : N.toConditional.IsViable h σ) (hσ : N.toConditional.IsDynamic σ) {x : V} {a : P → QLit}
    {A : Finset K} {d : G} (hb : N.Bound h x a A d) :
    N.toConditional.Respects σ (.inl x) (withUpper a A) d := by
  have hM : Function.Injective N.toConditional.obs := hN.obs_injective.sumMap Function.injective_id
  induction hb with
  | init x => exact fun s => .inl (hv.nonneg s _)
  | horizon _ ih =>
    rw [withUpper_ofOption] at ih ⊢
    exact ih.horizon hv
  | @lp x y l m c A w d hc _ hk hlm ih =>
    rw [withUpper_ofOption] at ih ⊢
    refine ih.lp hM hv hσ (x := .inl x) (l := Sum.elim l fun _ => none)
      (by simp [toConditional, Function.comp_def, hc]) ?_ ?_
    · rintro (p | k)
      exacts [hk p, by simp [labelUpper]]
    · rintro (p | k) b c hb hc
      exacts [hlm p b c hb hc, by simp at hb]
  | @lower k l A d hk _ ih =>
    rw [withUpper_ofOption] at ih ⊢
    have h₁ := (ih.lp hM hv hσ (con_true k).le (fun _ => rfl) (by
      rintro (p | j) b c hb hc
      · simp [onlyLabel] at hb
      · by_cases hj : j = k
        · subst hj; simp [labelUpper, hk] at hc
        · simp [onlyLabel, hj] at hb)).r0 (p := .inr k) hM
    have hl : Function.update (fun p => QLit.ofOption ((onlyLabel k true p).or (labelUpper l A p)))
        (.inr k) .none = fun p => .ofOption (labelUpper l A p) := by
      funext p
      rcases p with p | j
      · simp [onlyLabel]
      · by_cases hj : j = k
        · subst hj; simp [labelUpper, hk, QLit.ofOption]
        · simp [onlyLabel, hj]
    rw [hl, sub_zero] at h₁
    exact h₁.lp (x := .inl (N.act k)) (l := fun _ => none) hM hv hσ (by simp [toConditional])
      (by simp) (by simp)
  | @upper k l A d _ ih =>
    have h₁ := respects_obs hN hM hv hσ ih
    rw [withUpper_ofOption] at h₁ ⊢
    have h₂ := h₁.lp (k := labelUpper l (insert k A)) hM hv hσ (con_false k).le (by
      rintro (p | j)
      · simp [labelUpper, onlyLabel]
      · by_cases hj : j = k <;> simp [labelUpper, onlyLabel, hj]) (by
      rintro (p | j) b c hb hc
      · simp [onlyLabel] at hb
      · by_cases hj : j = k <;> simp_all [onlyLabel, labelUpper])
    rwa [show d + N.lower k - (N.lower k - N.upper k) = d + N.upper k by abel] at h₂
  | @removal k y a b A B d e hA hB _ _ ih₁ ih₂ =>
    refine ((respects_obs hN hM hv hσ ih₂).r3 (p := .inr k) hM ih₁).mono (min_comm _ _).le ?_
    rintro (p | j) c h₁ h₂
    · rw [star_comm] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · by_cases hj : j = k
      · subst hj; simp [withUpper, hB, QLit.star] at h₁
      · by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
          simp_all [withUpper, QLit.star]
  | r0 _ _ ih =>
    refine (ih.r0 (p := .inl _) hM).mono le_rfl ?_
    rintro (q | j) c h₁ h₂
    · simp only [withUpper, Function.update_apply, Sum.inl.injEq, Sum.elim_inl] at h₁ h₂ ⊢
      exact ⟨h₁, h₂⟩
    · simp only [withUpper, Function.update_of_ne (Sum.inr_ne_inl), Sum.elim_inr] at h₁ h₂ ⊢
      exact ⟨h₁, h₂⟩
  | @r3 p y a b A B d e _ _ _ _ _ ih₁ ih₂ =>
    refine (ih₁.r3 (p := .inl p) hM ih₂).mono le_rfl ?_
    rintro (q | j) c h₁ h₂
    · simp only [withUpper, Function.update_apply, Sum.inl.injEq, Sum.elim_inl] at h₁ h₂ ⊢
      exact ⟨h₁, h₂⟩
    · by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all [withUpper, QLit.star]

end Soundness

section Completeness

omit [AddCommGroup G] [DecidableEq V] [DecidableEq K] [Fintype P] [Fintype K] in
private theorem eq_of_inf_ite {p q : Prop} [Decidable p] [Decidable q] {a b w : G}
    (hw : (if p then (a : WithTop G) else ⊤) ⊓ (if q then (b : WithTop G) else ⊤) = w) :
    p ∧ a = w ∨ q ∧ b = w := by
  rcases min_choice (if p then (a : WithTop G) else ⊤) (if q then (b : WithTop G) else ⊤)
    with h | h <;> rw [h] at hw <;> split_ifs at hw with hp
  · exact .inl ⟨hp, WithTop.coe_injective hw⟩
  · simp at hw
  · exact .inr ⟨hp, WithTop.coe_injective hw⟩
  · simp at hw

variable [IsOrderedAddMonoid G] [DecidableEq P]

/-- The links that a label of the converted network needs to take their greatest durations. -/
private def uppers (a : P ⊕ K → QLit) : Finset K :=
  Finset.univ.filter fun k => a (.inr k) ≠ .none ∧ a (.inr k) ≠ .is true

/-- Where a bound of the converted network is found in `N`: one for the new observation of a link is
one for the start of the link. -/
private def Found (N : CSTNU V P K G) (h : G) (a : P ⊕ K → QLit) (d : G) : V ⊕ K → Prop
  | .inl x => N.Dom h x (a ∘ .inl) (uppers a) d
  | .inr k => N.Dom h (N.act k) (a ∘ .inl) (uppers a) (d - N.lower k)

omit [DecidableEq K] [Fintype P] [DecidableEq P] in
private theorem mem_uppers {a : P ⊕ K → QLit} {k : K} :
    k ∈ uppers a ↔ a (.inr k) ≠ .none ∧ a (.inr k) ≠ .is true := by
  simp [uppers]

private theorem Weaker.ne {u v : QLit} (h : Weaker u v) (hu : u ≠ .none ∧ u ≠ .is true) :
    v ≠ .none ∧ v ≠ .is true := by
  revert h hu
  rcases u with _ | (_ | _) | _ <;> rcases v with _ | (_ | _) | _ <;> decide

omit [DecidableEq V] [Fintype P] in
private theorem Found.mono {a b : P ⊕ K → QLit} {d e : G} {x : V ⊕ K} (hf : N.Found h a d x)
    (hab : ∀ p, Weaker (a p) (b p)) (he : e ≤ d) : N.Found h b e x := by
  have hu : uppers a ⊆ uppers b := fun k hk =>
    mem_uppers.mpr ((hab _).ne (mem_uppers.mp hk))
  cases x with
  | inl x => exact Dom.mono hf (fun p => hab _) hu he
  | inr k => exact Dom.mono hf (fun p => hab _) hu (sub_le_sub_right he _)

omit [DecidableEq V] [Fintype P] in
/-- A bound for the start of a link also gives one for its end. -/
private theorem Found.tgt [Archimedean G] (hN : N.WellFormed) {k : K} {l : P ⊕ K → Option Bool}
    {d : G} (hf : N.Found h (fun p => .ofOption (l p)) d (.inr k)) :
    N.Found h (fun p => .ofOption (l p)) d (.inl (N.tgt k)) :=
  (Dom.tgt hN (l := l ∘ .inl) hf).mono (fun _ => .rfl) (Finset.erase_subset _ _)
    (sub_add_cancel _ _).ge

/-- The rule `LP` of the converted network, for the constraints of a link. -/
private theorem Found.lp [Archimedean G] (hN : N.WellFormed) {x y : V ⊕ K}
    {l m c : P ⊕ K → Option Bool} {w d : G} (hw : N.toConditional.con x y l = (w : G))
    (hk : ∀ p, c p = (l p).or (m p)) (hlm : ∀ p b c, l p = some b → m p = some c → b = c)
    (hf : N.Found h (fun p => .ofOption (m p)) d y) :
    N.Found h (fun p => .ofOption (c p)) (d - w) x := by
  have hmc : ∀ p, Weaker (QLit.ofOption (m p)) (.ofOption (c p)) := fun p => by
    rw [hk]
    cases hl : l p with
    | none => exact .rfl
    | some b =>
      cases hm : m p with
      | none => exact .none
      | some b' => rw [hlm p b b' hl hm]; exact .rfl
  have hu : uppers (fun p => .ofOption (m p)) ⊆ uppers (fun p => .ofOption (c p)) := fun k hk =>
    mem_uppers.mpr ((hmc _).ne (mem_uppers.mp hk))
  rcases x with i | k <;> rcases y with j | k <;> simp only [toConditional] at hw
  · split_ifs at hw
    · exact (Dom.lp (k := c ∘ .inl) (m := m ∘ .inl) hw hf (fun p => hk _)
        fun p b c => hlm _ b c).mono (fun _ => .rfl) hu le_rfl
    · simp at hw
  · by_cases hl : ∀ p, l p = none
    · rw [ite_eq_left hl] at hw
      rcases eq_of_inf_ite hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Found.mono (x := .inl _) hf hmc le_rfl
      · exact (hf.tgt hN).mono hmc (sub_zero d).le
    rw [ite_eq_right hl] at hw
    split_ifs at hw with hl
    · obtain ⟨rfl, hl⟩ := hl
      obtain rfl := WithTop.coe_injective hw
      refine (Dom.upper (l := m ∘ .inl) hf).mono (fun p => hmc _)
        (Finset.insert_subset (mem_uppers.mpr ?_) hu) (le_of_eq (by abel))
      simp [hk, hl, onlyLabel, QLit.ofOption]
    · simp at hw
  · by_cases hl : ∀ p, l p = none
    · rw [ite_eq_left hl] at hw
      rcases eq_of_inf_ite hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Dom.mono hf (fun p => hmc _) hu (le_of_eq (by abel))
      · exact ((Dom.erase hN k hf).lower (l := m ∘ .inl) (Finset.notMem_erase k _)).mono
          (fun p => hmc _) ((Finset.erase_subset _ _).trans hu) le_rfl
    rw [ite_eq_right hl] at hw
    split_ifs at hw with hl
    · obtain ⟨rfl, hl⟩ := hl
      obtain rfl : (0 : G) = w := WithTop.coe_injective hw
      refine (Dom.lower (l := m ∘ .inl) (fun hk' => ?_) hf).mono (fun p => hmc _) hu
        (by rw [sub_zero])
      rw [mem_uppers] at hk'
      cases hm : m (.inr k) with
      | none => simp [hm, QLit.ofOption] at hk'
      | some b =>
        have := hlm (.inr k) true b (by simp [hl, onlyLabel]) hm
        simp [hm, ← this, QLit.ofOption] at hk'
    · simp at hw
  · simp at hw

/-- The rule `qR3*` of the converted network. -/
private theorem Found.r3 {p : P ⊕ K} {y : V ⊕ K} {a b : P ⊕ K → QLit} {d e : G}
    (hN : N.WellFormed) (ha : a p = .none) (h₁ : N.Found h a d (N.toConditional.obs p))
    (h₂ : N.Found h b e y) :
    N.Found h (fun q => (a q).star (Function.update b p .none q)) (min d e) y := by
  suffices ∀ (x : V) (r : G), 0 ≤ r → N.Dom h x (b ∘ .inl) (uppers b) (e - r) →
      N.Dom h x ((fun q => (a q).star (Function.update b p .none q)) ∘ .inl)
        (uppers fun q => (a q).star (Function.update b p .none q)) (min d e - r) by
    cases y with
    | inl x => simpa [Found] using this x 0 le_rfl (by simpa [Found] using h₂)
    | inr k => exact this _ _ (hN.lower_pos k).le h₂
  intro x r hr h₂
  have hle : min d e - r ≤ min d (e - r) :=
    le_min ((sub_le_self _ hr).trans (min_le_left _ _)) (sub_le_sub_right (min_le_right _ _) r)
  have hua : uppers a ⊆ uppers fun q => (a q).star (Function.update b p .none q) := fun k hk =>
    mem_uppers.mpr ((weaker_star_left _ _).ne (mem_uppers.mp hk))
  have hub : ∀ k ∈ uppers b, .inr k ≠ p →
      k ∈ uppers fun q => (a q).star (Function.update b p .none q) := fun k hk hkp => by
    refine mem_uppers.mpr ((weaker_star_right (a (.inr k)) _).ne ?_)
    rw [Function.update_of_ne hkp]
    exact mem_uppers.mp hk
  rcases p with p | k
  · refine (Dom.r3 (a := a ∘ .inl) (b := b ∘ .inl) ha h₁ h₂).mono (fun q => ?_)
      (Finset.union_subset hua fun k hk => hub k hk Sum.inr_ne_inl) hle
    simp only [Function.comp_apply, Function.update_apply, Sum.inl.injEq]
    exact .rfl
  · change N.Found h a d (.inr k) at h₁
    have hka : k ∉ uppers a := fun hk => (mem_uppers.mp hk).1 ha
    refine ((h₂.mono (fun _ => .rfl) (Finset.subset_insert_iff.mpr subset_rfl) le_rfl).removal
      hka h₁).mono (fun q => ?_) (Finset.union_subset (fun j hj => ?_) hua)
      (hle.trans_eq (by rw [sub_add_cancel, min_comm]))
    · simp only [Function.comp_apply, Function.update_of_ne Sum.inl_ne_inr]
      exact (weaker_star_right _ _).star (weaker_star_left _ _)
    · exact hub j (Finset.mem_of_mem_erase hj) fun h =>
        Finset.ne_of_mem_erase hj (Sum.inr_injective h)

/-- **Completeness**: every bound of the converted network is found in `N`. -/
private theorem found [Archimedean G] (hN : N.WellFormed) {x : V ⊕ K} {a : P ⊕ K → QLit} {d : G}
    (hb : N.toConditional.Bound h x a d) : N.Found h a d x := by
  induction hb with
  | init x =>
    cases x with
    | inl x => exact .of_nonpos le_rfl
    | inr k => exact .of_nonpos (sub_nonpos.mpr (hN.lower_pos k).le)
  | @horizon x l d _ ih =>
    cases x with
    | inl x => exact Dom.horizon (l := l ∘ .inl) ih
    | inr k => exact Dom.horizon (l := l ∘ .inl) (ih.tgt hN)
  | lp hc _ hk hlm ih => exact .lp hN hc hk hlm ih
  | @r0 p a d _ _ ih =>
    rcases p with p | k
    · refine (Dom.r0 (a := a ∘ .inl) ih).mono (fun q => ?_) (fun k hk => ?_) le_rfl
      · simp only [Function.comp_apply, Function.update_apply, Sum.inl.injEq]
        exact .rfl
      · simpa [mem_uppers] using hk
    · change N.Found h a d (.inr k) at ih
      refine (Dom.act_erase hN ih).mono (fun q => ?_) (fun j hj => ?_) le_rfl
      · simp only [Function.comp_apply, Function.update_of_ne Sum.inl_ne_inr]
        exact .rfl
      · obtain ⟨hj, hj'⟩ := Finset.mem_erase.mp hj
        rw [mem_uppers] at hj' ⊢
        rwa [Function.update_of_ne fun h => hj (Sum.inr_injective h)]
  | r3 _ ha _ _ _ ih₁ ih₂ => exact .r3 hN ha ih₁ ih₂

end Completeness

end Convert

/-! ### The main result -/

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq P] [DecidableEq K]
  {N : CSTNU V P K G} {h : G}

/-- **The rules are sound.** If a viable dynamic strategy exists, they give no contradiction. -/
theorem IsDynamicallyControllable.not_hasContradiction [Finite V] (hN : N.WellFormed)
    (hc : N.IsDynamicallyControllable h) : ¬ N.HasContradiction h := by
  classical
  have := Fintype.ofFinite V
  have : Fintype P := Fintype.ofInjective _ hN.obs_injective
  have : Fintype K := Fintype.ofInjective _ hN.tgt_injective
  rintro ⟨l, A, d, hd, hb⟩
  obtain ⟨σ, hv, hσ⟩ := (toConditional_iff hN).mpr hc
  have hr := hb.respects hN hv hσ
  rw [withUpper_ofOption] at hr
  have := hr.le (s := fun p => (labelUpper l A p).getD false) fun p b hl => by simp [hl]
  rw [show (.inl N.zero : V ⊕ K) = N.toConditional.zero from rfl, hv.zero] at this
  exact absurd hd (not_lt.mpr this)

/-- **The rules are sound and complete.** A viable dynamic strategy within the horizon `h` exists if
and only if the rules give no contradiction. -/
theorem isDynamicallyControllable_iff [Archimedean G] [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllable h ↔ ¬ N.HasContradiction h := by
  classical
  have := Fintype.ofFinite V
  have : Fintype P := Fintype.ofInjective _ hN.obs_injective
  have : Fintype K := Fintype.ofInjective _ hN.tgt_injective
  refine ⟨fun hc => hc.not_hasContradiction hN, fun hc => ?_⟩
  rw [← toConditional_iff hN, CSTN.isDynamicallyConsistent_iff
    (hN.obs_injective.sumMap Function.injective_id)]
  rintro ⟨l, d, hd, hb⟩
  obtain ⟨b, B, e, h₁, h₂, -, h₃⟩ := found hN hb
  obtain ⟨m, rfl, -⟩ := exists_label (l := l ∘ .inl) h₂
  exact hc ⟨m, B, e, hd.trans_le h₁, h₃⟩

omit [DecidableEq P] [DecidableEq K] in
/-- **A long enough horizon makes no difference.** Let `M` be at least every greatest duration, and
let no constraint have a bound below `-M`. If a network with `n` time-points and `m` links has a
viable dynamic strategy, then it has one that ends by `(n + m - 1) • M`. -/
theorem isDynamicallyControllable_iff_exists [Finite V] (hN : N.WellFormed) {M H : G} (hM : 0 ≤ M)
    (hc : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hu : ∀ k, N.upper k ≤ M)
    (hH : (Nat.card V + Nat.card K - 1) • M ≤ H) :
    N.IsDynamicallyControllable H ↔ ∃ h, N.IsDynamicallyControllable h := by
  classical
  have := Fintype.ofFinite V
  have : Fintype P := Fintype.ofInjective _ hN.obs_injective
  have : Fintype K := Fintype.ofInjective _ hN.tgt_injective
  simp_rw [← toConditional_iff hN]
  refine CSTN.isDynamicallyConsistent_iff_exists (hN.obs_injective.sumMap Function.injective_id) hM
    (fun x y l => ?_) (by rwa [Nat.card_sum])
  have h₁ : ∀ k, -M ≤ N.lower k := fun k =>
    (neg_nonpos.mpr hM).trans (hN.lower_pos k).le
  have h₂ : ∀ k, -M ≤ N.lower k - N.upper k := fun k => by
    rw [neg_le_sub_iff_le_add]
    exact (hu k).trans (le_add_of_nonneg_left (hN.lower_pos k).le)
  have h₃ : ∀ k, -M ≤ -N.lower k := fun k =>
    neg_le_neg ((hN.lower_le_upper k).trans (hu k))
  have h₄ : ∀ k, -M ≤ N.upper k - N.lower k := fun k =>
    (neg_nonpos.mpr hM).trans (sub_nonneg.mpr (hN.lower_le_upper k))
  have h₅ : ((-M : G) : WithTop G) ≤ 0 := WithTop.coe_le_coe.mpr (neg_nonpos.mpr hM)
  rcases x with i | k <;> rcases y with j | k <;> simp only [toConditional] <;>
    (try split_ifs) <;>
    first
    | exact hc _ _ _
    | exact le_top
    | exact h₅
    | exact WithTop.coe_le_coe.mpr (h₂ _)
    | exact le_inf (by first | exact WithTop.coe_le_coe.mpr (h₁ _) | exact le_top)
        (by first | exact h₅ | exact le_top)
    | exact le_inf (by first | exact WithTop.coe_le_coe.mpr (h₃ _) | exact le_top)
        (by first | exact WithTop.coe_le_coe.mpr (h₄ _) | exact le_top)

/-- No bound is above the horizon, unless there is a contradiction. -/
theorem Bound.le_horizon (hc : ¬ N.HasContradiction h) {x : V} {a : P → QLit} {A : Finset K} {d : G}
    (hb : N.Bound h x a A d) : d ≤ h := by
  have key : ∀ {x} {l : P → Option Bool} {A d}, N.Bound h x (fun p => .ofOption (l p)) A d →
      d ≤ h := fun hb => sub_nonpos.mp (not_lt.mp fun hd => hc ⟨_, _, _, hd, .horizon hb⟩)
  induction hb with
  | init => exact key (l := fun _ => none) (.init N.zero)
  | horizon hb => exact key (.horizon hb)
  | lp hw hb hk hlm => exact key (.lp hw hb hk hlm)
  | lower hk hb => exact key (.lower hk hb)
  | upper hb => exact key (.upper hb)
  | removal _ _ _ _ ih _ => exact (min_le_left _ _).trans ih
  | r0 _ _ ih => exact ih
  | r3 _ _ _ _ _ ih _ => exact (min_le_left _ _).trans ih

end CSTNU

end Cslib.Algorithms.TemporalNetworks
