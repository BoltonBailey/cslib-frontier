/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Basic.Real.Embedding
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Constraint propagation for conditional temporal networks

Three rules derive lower bounds for the time-points of a conditional network. This file proves that
they characterize when the network can be executed within a given horizon: there is a viable
dynamic strategy that ends by then if and only if no positive lower bound is derived for the
time-point that is executed at time `0` (`CSTN.isDynamicallyConsistent_iff`).

A bound has a *q-label*. Besides truth values it can ask that a proposition is `unknown`. A bound
with this label only has to hold until the proposition is observed.

## The proof

*Soundness.* Every derived bound holds for every viable dynamic strategy: `x` comes at `d` or later,
unless something observed before `x` contradicts the q-label.

*Completeness.* The strategy always executes a time-point whose bound is least, at the time of this
bound. Only bounds count whose q-label agrees with the observations. If every time-point that is
left has a bound of at least `m`, then each has one that uses only what is observed (`spread`). So
the times do not decrease, and a constraint that is violated would give a larger bound.

This needs that there is a greatest bound, although the rules can derive infinitely many
(`exists_isGreatest_bound`). Take the suprema of the bounds, for every time-point and q-label. There
are finitely many, so there is an `ε` below all relevant differences. If a supremum is not attained,
every bound stays at least `ε` below it, by induction on the derivation. This is a contradiction.

## Relation to the source

The main result is Theorem 1 of [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler], but
for a given horizon and for what the rules can derive, not for an algorithm. The differences in the
definitions are listed in `Conditional.Basic`. Also:

* Theorem 1 is about executing the network at all. Its algorithm adds that all times are between `0`
  and `M * n`, for the number `n` of time-points and the largest absolute value `M` of a negative
  bound. The source cites a proof, for rational bounds, that this horizon makes no difference.
  `Conditional.Horizon` proves it for the definition used here. For a small horizon it does make a
  difference.
* The source assumes rational bounds, and real times. Here both lie in any Archimedean linearly
  ordered group, for example the real numbers. Without this condition the rules are still sound, but
  not complete (see the last example).
* The strategy of the source executes the time-point at `0` first, and then all time-points with the
  least bound together. Here they are executed one by one, in any order. The source checks the
  strategy by looking at the possible negative loops, here every constraint is checked directly.
* The result is about what the rules can derive, not about termination or running time.
  `Conditional.Checker` has a program that applies them.

## Main definitions

* `CSTN.QLit`, `CSTN.QLit.star`: the entries of a q-label, and how two are combined.
* `CSTN.Bound`: the lower bounds that the rules derive.
* `CSTN.HasContradiction`: a positive bound is derived for the time-point at `0`.
* `CSTN.Respects`: a strategy meets a bound with a q-label.

## Main results

* `CSTN.IsDynamicallyConsistent.not_hasContradiction`: the rules are sound.
* `CSTN.isDynamicallyConsistent_iff`: they are sound and complete.

## References

* [Hunsberger and Posenato, *Simpler and Faster Algorithm for Checking the Dynamic Consistency of
  Conditional Simple Temporal Networks*][HunsbergerPosenato2018Simpler], Table 1, Definitions 9, 10,
  18 and 19, Lemmas 2-4 and 6, and Theorem 1.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {V P G : Type*}

/-- What a q-label says about one proposition: nothing, a truth value, or that it is unknown. -/
inductive QLit
  | none
  | is (b : Bool)
  | unknown
deriving @[expose] DecidableEq

/-- Combine two entries. Two different ones only hold together while the value is unknown. If one
says nothing, the result is the other one. -/
@[expose] def QLit.star : QLit → QLit → QLit
  | .none, b => b
  | a, .none => a
  | a, b => if a = b then a else .unknown

/-- An entry of a label as an entry of a q-label. -/
@[expose] def QLit.ofOption : Option Bool → QLit
  | .none => .none
  | some b => .is b

instance : Finite QLit :=
  Finite.of_surjective (fun o : Option (Option Bool) => o.elim .unknown .ofOption) <| by
    rintro (_ | b | _)
    exacts [⟨some none, rfl⟩, ⟨some (some b), rfl⟩, ⟨none, rfl⟩]

section Rules

variable [AddCommGroup G] [LinearOrder G]

/-- `N.Bound h x a d` if the rules derive that `x` comes at `d` or later under the q-label `a`. -/
inductive Bound [DecidableEq P] (N : CSTN V P G) (h : G) : V → (P → QLit) → G → Prop
  /-- No time is negative. -/
  | init (x) : N.Bound h x (fun _ => .none) 0
  /-- The rule `LP` for the constraint that `x` comes at `h` or earlier. -/
  | horizon {x} {l : P → Option Bool} {d} (hb : N.Bound h x (fun p => .ofOption (l p)) d) :
      N.Bound h N.zero (fun p => .ofOption (l p)) (d - h)
  /-- The rule `LP`: `x` comes at most `w` before `y`. The labels `l` and `m` do not contradict each
  other, and `k` is their conjunction. -/
  | lp {x y} {l m k : P → Option Bool} {w d} (hc : N.con x y l = (w : G))
      (hb : N.Bound h y (fun p => .ofOption (m p)) d) (hk : ∀ p, k p = (l p).or (m p))
      (hlm : ∀ p b c, l p = some b → m p = some c → b = c) :
      N.Bound h x (fun p => .ofOption (k p)) (d - w)
  /-- The rule `qR0`: a positive bound for an observation cannot depend on its own result. -/
  | r0 {p} {a : P → QLit} {d} (hd : 0 < d) (hb : N.Bound h (N.obs p) a d) :
      N.Bound h (N.obs p) (Function.update a p .none) d
  /-- The rule `qR3*`: before `p` is observed, a bound for `y` cannot depend on it. -/
  | r3 {p y} {a b : P → QLit} {d e} (hd : 0 < d) (ha : a p = .none) (hp : b p ≠ .none)
      (h₁ : N.Bound h (N.obs p) a d) (h₂ : N.Bound h y b e) :
      N.Bound h y (fun q => (a q).star (Function.update b p .none q)) (min d e)

/-- The rules derive a positive lower bound for the time-point at `0`, under a label without
`unknown`. In the source this is a negative loop with a consistent label. -/
@[expose] def HasContradiction [DecidableEq P] (N : CSTN V P G) (h : G) : Prop :=
  ∃ (l : P → Option Bool) (d : G), 0 < d ∧ N.Bound h N.zero (fun p => .ofOption (l p)) d

end Rules

variable {N : CSTN V P G}

section Soundness

variable [AddCommGroup G] [LinearOrder G] {h : G} {σ : Strategy V P G}

/-- In every scenario `x` comes at `d` or later, unless something observed before contradicts
`a`. -/
@[expose] def Respects (N : CSTN V P G) (σ : Strategy V P G) (x : V) (a : P → QLit)
    (d : G) : Prop :=
  ∀ s, d ≤ σ.time s x ∨ ∃ p, a p ≠ .none ∧ a p ≠ .is (s p) ∧
    N.Before σ (σ.time s x) (N.pos σ s x) s p

omit [AddCommGroup G] in
/-- A valid bound under an ordinary label holds in all scenarios that agree with the label. -/
theorem Respects.le {x : V} {l : P → Option Bool} {d : G}
    (h : N.Respects σ x (fun p => .ofOption (l p)) d) {s : P → Bool} (hs : Sat s l) :
    d ≤ σ.time s x := by
  refine (h s).resolve_right ?_
  rintro ⟨p, h₁, h₂, -⟩
  cases hl : l p with
  | none => simp [hl, QLit.ofOption] at h₁
  | some b => simp [hl, QLit.ofOption, hs p b hl] at h₂

omit [AddCommGroup G] in
private theorem IsDynamic.respects (hN : Function.Injective N.obs) (hσ : N.IsDynamic σ) {x : V}
    {l : P → Option Bool} {d : G} (h : ∀ s, Sat s l → d ≤ σ.time s x) :
    N.Respects σ x (fun p => QLit.ofOption (l p)) d := by
  classical
  intro s
  by_contra! hc
  obtain ⟨hlt, hc⟩ := hc
  let s' : P → Bool := fun p => (l p).getD (s p)
  have h₁ : ∀ p, N.Before σ (σ.time s x) (N.pos σ s x) s p → s' p = s p := by
    intro p hp
    cases hl : l p with
    | none => simp [s', hl]
    | some b =>
      have : QLit.ofOption (l p) = .is (s p) := by
        by_contra hne
        exact hc p (by simp [hl, QLit.ofOption]) hne hp
      simp only [hl, QLit.ofOption, QLit.is.injEq] at this
      simp [s', hl, this]
  have h₂ := h s' fun p b hl => by simp [s', hl]
  rw [hσ.time_eq hN h₁] at h₂
  exact absurd hlt (not_lt.mpr h₂)

variable [IsOrderedAddMonoid G] [DecidableEq P]

omit [AddCommGroup G] [IsOrderedAddMonoid G] [DecidableEq P] in
/-- A bound also holds under a label that is contradicted whenever the old one is. -/
theorem Respects.mono {x : V} {a b : P → QLit} {d e : G} (hr : N.Respects σ x a d) (he : e ≤ d)
    (hab : ∀ p c, a p ≠ .none → a p ≠ .is c → b p ≠ .none ∧ b p ≠ .is c) : N.Respects σ x b e :=
  fun s => (hr s).imp he.trans fun ⟨p, h₁, h₂, h₃⟩ =>
    ⟨p, (hab p _ h₁ h₂).1, (hab p _ h₁ h₂).2, h₃⟩

omit [DecidableEq P] in
/-- The rule `LP` for the horizon keeps bounds valid. -/
theorem Respects.horizon (hv : N.IsViable h σ) {x : V} {l : P → Option Bool} {d : G}
    (hr : N.Respects σ x (fun p => .ofOption (l p)) d) :
    N.Respects σ N.zero (fun p => .ofOption (l p)) (d - h) := fun s => .inl <| by
  have hs : Sat (fun p => (l p).getD false) l := fun p b hl => by simp [hl]
  rw [hv.zero]
  exact sub_nonpos.mpr ((hr.le hs).trans (hv.le _ x))

omit [DecidableEq P] in
/-- The rule `LP` keeps bounds valid. -/
theorem Respects.lp (hN : Function.Injective N.obs) (hv : N.IsViable h σ) (hσ : N.IsDynamic σ)
    {x y : V} {l m k : P → Option Bool} {w d : G} (hc : N.con x y l ≤ (w : G))
    (hr : N.Respects σ y (fun p => .ofOption (m p)) d) (hk : ∀ p, k p = (l p).or (m p))
    (hlm : ∀ p b c, l p = some b → m p = some c → b = c) :
    N.Respects σ x (fun p => .ofOption (k p)) (d - w) := by
  refine hσ.respects hN fun s hs => ?_
  have h₁ : Sat s l := fun p b hl => hs p b (by simp [hk, hl])
  have h₂ : Sat s m := fun p b hm => by
    cases hl : l p with
    | none => exact hs p b (by simp [hk, hl, hm])
    | some c => rw [← hlm p c b hl hm]; exact h₁ p c hl
  have h₃ : σ.time s y ≤ σ.time s x + w := by
    exact_mod_cast (hv.meets s x y l h₁).trans (add_le_add_right hc _)
  exact sub_le_iff_le_add.mpr ((hr.le h₂).trans h₃)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The rule `qR0` keeps bounds valid. -/
theorem Respects.r0 (hN : Function.Injective N.obs) {p : P} {a : P → QLit} {d : G}
    (hr : N.Respects σ (N.obs p) a d) :
    N.Respects σ (N.obs p) (Function.update a p .none) d := by
  refine fun s => (hr s).imp id ?_
  rintro ⟨q, h₁, h₂, h₃⟩
  have hq : q ≠ p := by
    rintro rfl
    have := h₃.2
    rw [pos_obs hN] at this
    exact lt_irrefl _ this
  exact ⟨q, by simpa [hq] using h₁, by simpa [hq] using h₂, h₃⟩

/-- A combination of two entries is contradicted if one of them is. -/
private theorem QLit.star_ne {u v : QLit} {c : Bool}
    (h : u ≠ .none ∧ u ≠ .is c ∨ v ≠ .none ∧ v ≠ .is c) : u.star v ≠ .none ∧ u.star v ≠ .is c := by
  revert h
  rcases u with _ | b | _ <;> rcases v with _ | b' | _ <;> simp only [QLit.star] <;>
    try split_ifs
  all_goals simp_all

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The rule `qR3*` keeps bounds valid. -/
theorem Respects.r3 (hN : Function.Injective N.obs) {p : P} {y : V} {a b : P → QLit} {d e : G}
    (h₁ : N.Respects σ (N.obs p) a d) (h₂ : N.Respects σ y b e) :
    N.Respects σ y (fun q => (a q).star (Function.update b p .none q)) (min d e) := by
  intro s
  by_cases hy : min d e ≤ σ.time s y
  · exact .inl hy
  refine .inr ?_
  obtain ⟨q, h₁', h₂', h₃⟩ := (h₂ s).resolve_left fun h => hy ((min_le_right _ _).trans h)
  by_cases hq : q = p
  · subst hq
    obtain ⟨r, g₁, g₂, g₃⟩ := (h₁ s).resolve_left fun h =>
      hy ((min_le_left _ _).trans (h.trans h₃.1))
    have := QLit.star_ne (v := Function.update b q .none r) (.inl ⟨g₁, g₂⟩)
    refine ⟨r, this.1, this.2, g₃.1.trans h₃.1, ?_⟩
    have := g₃.2
    rw [pos_obs hN] at this
    exact this.trans h₃.2
  · have := QLit.star_ne (u := a q) (v := Function.update b p .none q) (c := s q)
      (.inr (by simpa [hq] using ⟨h₁', h₂'⟩))
    exact ⟨q, this.1, this.2, h₃⟩

/-- Every derived bound holds. -/
private theorem Bound.respects (hN : Function.Injective N.obs) (hv : N.IsViable h σ)
    (hσ : N.IsDynamic σ) {x : V} {a : P → QLit} {d : G} (hb : N.Bound h x a d) :
    N.Respects σ x a d := by
  induction hb with
  | init x => exact fun s => .inl (hv.nonneg s x)
  | horizon _ ih => exact ih.horizon hv
  | lp hc _ hk hlm ih => exact ih.lp hN hv hσ hc.le hk hlm
  | r0 _ _ ih => exact ih.r0 hN
  | r3 _ _ _ _ _ ih₁ ih₂ => exact ih₁.r3 hN ih₂

/-- **The rules are sound.** If a viable dynamic strategy exists, they give no contradiction. -/
theorem IsDynamicallyConsistent.not_hasContradiction (hN : Function.Injective N.obs)
    (h' : N.IsDynamicallyConsistent h) : ¬ N.HasContradiction h := by
  obtain ⟨σ, hv, hσ⟩ := h'
  rintro ⟨l, d, hd, hb⟩
  have := (hb.respects hN hv hσ).le (s := fun p => (l p).getD false) fun p b hl => by simp [hl]
  rw [hv.zero] at this
  exact absurd hd (not_lt.mpr this)

end Soundness

section Completeness

variable [AddCommGroup G] [LinearOrder G] [DecidableEq P] {h : G}

/-- The q-label `a` agrees with what is known: it has no `unknown` for a known proposition. -/
private def Appl (a : P → QLit) (k : P → Option Bool) : Prop :=
  ∀ p b, k p = some b → a p = .none ∨ a p = .is b

/-- **Spreading.** If every time-point outside `E` has a bound of at least `m`, then it has one that
uses only what is known. -/
private theorem spread [Finite P] {k : P → Option Bool} {E : Set V}
    (hk : ∀ p, k p = none → N.obs p ∉ E) {m : G}
    (hb : ∀ x ∉ E, ∃ a d, Appl a k ∧ N.Bound h x a d ∧ m ≤ d) {x : V} (hx : x ∉ E) :
    ∃ (l : P → Option Bool) (d : G), (∀ p b, l p = some b → k p = some b) ∧
      N.Bound h x (fun p => QLit.ofOption (l p)) d ∧ m ≤ d := by
  rcases le_or_gt m 0 with hm | hm
  · exact ⟨fun _ => none, 0, by simp, .init x, hm⟩
  have := Fintype.ofFinite P
  suffices ∀ S : Finset P, (∀ p ∈ S, k p = none) → ∀ x ∉ E, ∃ a d, Appl a k ∧ N.Bound h x a d ∧
      m ≤ d ∧ ∀ p ∈ S, a p = .none by
    obtain ⟨a, d, h₁, h₂, h₃, h₄⟩ := this (Finset.univ.filter fun p => k p = none) (by simp) x hx
    have ha : a = fun p => QLit.ofOption (if a p = .none then none else k p) := by
      funext p
      by_cases hp : a p = .none
      · simp [hp, QLit.ofOption]
      · cases hkp : k p with
        | none => exact absurd (h₄ p (by simp [hkp])) hp
        | some b => simpa [hp, QLit.ofOption] using (h₁ p b hkp).resolve_left hp
    refine ⟨_, d, fun p b h => ?_, ha ▸ h₂, h₃⟩
    split_ifs at h
    exact h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ x hx
    obtain ⟨a, d, h₁, h₂, h₃⟩ := hb x hx
    exact ⟨a, d, h₁, h₂, h₃, by simp⟩
  | insert p S _ ih =>
    intro hS x hx
    have hS' : ∀ q ∈ S, k q = none := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp : k p = none := hS p (Finset.mem_insert_self _ _)
    obtain ⟨a, d, a₁, a₂, a₃, a₄⟩ := ih hS' _ (hk p hp)
    obtain ⟨b, e, b₁, b₂, b₃, b₄⟩ := ih hS' x hx
    have hne : ∀ q c, k q = some c → q ≠ p := by rintro q c hq rfl; simp [hp] at hq
    by_cases hbp : b p = .none
    · refine ⟨b, e, b₁, b₂, b₃, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      exacts [hbp, b₄ q hq]
    refine ⟨_, _, fun q c hq => ?_, .r3 (hm.trans_le a₃)
      (Function.update_self p _ a) hbp (.r0 (hm.trans_le a₃) a₂) b₂, le_min a₃ b₃, fun q hq => ?_⟩
    · rw [Function.update_of_ne (hne q c hq), Function.update_of_ne (hne q c hq)]
      rcases a₁ q c hq with h | h <;> rcases b₁ q c hq with h' | h' <;> simp [h, h', QLit.star]
    · by_cases hqp : q = p
      · subst hqp; simp [QLit.star]
      · have hq := (Finset.mem_insert.mp hq).resolve_left hqp
        simp [hqp, a₄ q hq, b₄ q hq, QLit.star]

private theorem le_zero (hc : ¬ N.HasContradiction h) {l : P → Option Bool} {d : G}
    (hb : N.Bound h N.zero (fun p => .ofOption (l p)) d) : d ≤ 0 :=
  not_lt.mp fun hd => hc ⟨l, d, hd, hb⟩

private theorem Bound.le_zero_of_eq (hc : ¬ N.HasContradiction h) {x : V} {a : P → QLit} {d : G}
    (hb : N.Bound h x a d) : x = N.zero → d ≤ 0 := by
  induction hb with
  | init => exact fun _ => le_rfl
  | horizon hb => exact fun _ => le_zero hc (.horizon hb)
  | lp hw hb hk hlm =>
    rintro rfl
    exact le_zero hc (.lp hw hb hk hlm)
  | r0 _ _ ih => exact ih
  | r3 _ _ _ _ _ _ ih => exact fun hx => (min_le_right _ _).trans (ih hx)

variable [IsOrderedAddMonoid G]

/-- No bound is above the horizon, unless there is a contradiction. -/
theorem Bound.le_horizon (hc : ¬ N.HasContradiction h) {x : V} {a : P → QLit} {d : G}
    (hb : N.Bound h x a d) : d ≤ h := by
  have h₀ : 0 ≤ h := by
    have := le_zero hc (d := 0 - h) (.horizon (l := fun _ => none) (.init N.zero))
    simpa using this
  have key : ∀ {x} {l : P → Option Bool} {d}, N.Bound h x (fun p => .ofOption (l p)) d →
      d ≤ h :=
    fun hb => sub_nonpos.mp (le_zero hc (.horizon hb))
  induction hb with
  | init => exact h₀
  | horizon hb => exact key (.horizon hb)
  | lp hw hb hk hlm => exact key (.lp hw hb hk hlm)
  | r0 _ _ ih => exact ih
  | r3 _ _ _ _ _ ih _ => exact (min_le_left _ _).trans ih

/-! #### The greatest bound -/

section Greatest

/-- Finitely many real numbers have a least difference. -/
private theorem exists_gap {R : Set ℝ} (hR : R.Finite) :
    ∃ ε > 0, ∀ r ∈ R, ∀ t ∈ R, r < t → r ≤ t - ε := by
  rcases R.subsingleton_or_nontrivial with h | h
  · exact ⟨1, one_pos, fun r hr t ht hlt => absurd (h hr ht) hlt.ne⟩
  · refine ⟨R.infsep, hR.infsep_pos_iff_nontrivial.mpr h, fun r hr t ht hlt => ?_⟩
    have := Set.infsep_le_dist_of_mem ht hr hlt.ne'
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] at this
    linarith

/-- An element of `S` that is not less than `d` and exceeds `r`. -/
private theorem exists_ge_gt {S : Set ℝ} {s d r : ℝ} (hs : IsLUB S s) (hd : d ∈ S)
    (hr : r < s) :
    ∃ d' ∈ S, d ≤ d' ∧ r < d' := by
  obtain ⟨c, hc, h, -⟩ := hs.exists_between hr
  rcases le_total d c with h' | h'
  exacts [⟨c, hc, h', h⟩, ⟨d, hd, le_rfl, h.trans_le h'⟩]

/-- If `T` contains `S` shifted by `w` and does not attain its supremum, then a gap below the
supremum of `S` gives one below that of `T`. -/
private theorem sub_le_sub_gap {S T : Set ℝ} {s t ε d w : ℝ} (hs : IsLUB S s) (ht : IsLUB T t)
    (gap : s - w < t → s - w ≤ t - ε) (hd : d ∈ S) (H : ∀ d' ∈ S, d ≤ d' → d' - w ∈ T)
    (ih : s ∉ S → d ≤ s - ε) (hT : t ∉ T) : d - w ≤ t - ε := by
  have hle : s - w ≤ t := le_of_forall_lt fun r hr => by
    obtain ⟨d', h₁, h₂, h₃⟩ := exists_ge_gt hs hd (r := r + w) (by linarith)
    linarith [ht.1 (H d' h₁ h₂)]
  rcases hle.lt_or_eq with h | h
  · linarith [gap h, hs.1 hd]
  · linarith [ih fun hs' => hT (h ▸ H s hs' (hs.1 hd))]

/-- The same for minima of elements of `S` and `T`. -/
private theorem min_le_sub_gap {S T U : Set ℝ} {s t u ε d e : ℝ} (hs : IsLUB S s)
    (ht : IsLUB T t) (hu : IsLUB U u) (hst : s ≤ t)
    (gap : s < u → s ≤ u - ε) (hd : d ∈ S) (he : e ∈ T)
    (H : ∀ d' ∈ S, d ≤ d' → ∀ e' ∈ T, e ≤ e' → min d' e' ∈ U)
    (ih₁ : s ∉ S → d ≤ s - ε) (ih₂ : t ∉ T → e ≤ t - ε) (hU : u ∉ U) : min d e ≤ u - ε := by
  have hle : s ≤ u := le_of_forall_lt fun r hr => by
    obtain ⟨d', h₁, h₂, h₃⟩ := exists_ge_gt hs hd hr
    obtain ⟨e', g₁, g₂, g₃⟩ := exists_ge_gt ht he (hr.trans_le hst)
    exact (lt_min h₃ g₃).trans_le (hu.1 (H d' h₁ h₂ e' g₁ g₂))
  rcases hle.lt_or_eq with h | rfl
  · linarith [gap h, hs.1 hd, min_le_left d e]
  by_cases hs' : s ∈ S
  · have key : ∀ e' ∈ T, e ≤ e' → ¬ s ≤ e' := fun e' h₁ h₂ h₃ =>
      hU (min_eq_left h₃ ▸ H s hs' (hs.1 hd) e' h₁ h₂)
    rcases hst.lt_or_eq with h | rfl
    · obtain ⟨e', g₁, g₂, g₃⟩ := exists_ge_gt ht he h
      exact absurd g₃.le (key e' g₁ g₂)
    · linarith [ih₂ fun h => key s h (ht.1 he) le_rfl, min_le_right d e]
  · linarith [ih₁ hs', min_le_left d e]

end Greatest

/-- If the rules derive a bound for `x` under the q-label `a`, they derive a greatest one. -/
private theorem exists_isGreatest_bound [Archimedean G] [Finite V] [Finite P]
    (hc : ¬ N.HasContradiction h) {x : V} {a : P → QLit} {d₀ : G} (h₀ : N.Bound h x a d₀) :
    ∃ d, IsGreatest {d | N.Bound h x a d} d := by
  obtain ⟨f, hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective G
  have hfm : StrictMono f := f.monotone'.strictMono_of_injective hf
  let S : V × (P → QLit) → Set ℝ := fun q => f '' {d | N.Bound h q.1 q.2 d}
  let s := fun q => sSup (S q)
  have hs : ∀ {x a d}, N.Bound h x a d → IsLUB (S (x, a)) (s (x, a)) := fun hb =>
    isLUB_csSup ⟨_, _, hb, rfl⟩
      ⟨f h, Set.forall_mem_image.mpr fun _ he => hfm.monotone (Bound.le_horizon hc he)⟩
  -- The numbers whose differences matter: the suprema, before and after one step of a rule.
  let R : Set ℝ := insert 0 (Set.range s ∪ Set.range (fun q => s q - f h) ∪
    Set.range fun e : (V × (P → QLit)) × V × V × (P → Option Bool) =>
      s e.1 - f ((N.con e.2.1 e.2.2.1 e.2.2.2).untopD 0))
  have mem : ∀ q, s q ∈ R := fun q => .inr (.inl (.inl ⟨q, rfl⟩))
  obtain ⟨ε, hε, gap⟩ := exists_gap (R := R) <|
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).insert _
  have key : ∀ {x a d}, N.Bound h x a d → s (x, a) ∉ S (x, a) → f d ≤ s (x, a) - ε := by
    intro x a d hb
    induction hb with
    | init x =>
      intro hn
      have hb : N.Bound h x (fun _ => .none) 0 := .init x
      rw [map_zero]
      refine gap _ (.inl rfl) _ (mem _) (lt_of_le_of_ne ?_ fun h' => hn ?_)
      · exact (hs hb).1 ⟨0, hb, map_zero f⟩
      · exact h' ▸ ⟨0, hb, map_zero f⟩
    | @horizon x l d hb ih =>
      rw [map_sub]
      have hr : s (x, fun p => .ofOption (l p)) - f h ∈ R := .inr (.inl (.inr ⟨_, rfl⟩))
      refine sub_le_sub_gap (hs hb) (hs (.horizon hb)) (gap _ hr _ (mem _)) ⟨d, hb, rfl⟩ ?_ ih
      rintro _ ⟨d', hb', rfl⟩ -
      exact ⟨_, .horizon hb', map_sub f _ _⟩
    | @lp x y l m k w d hw hb hk hlm ih =>
      rw [map_sub]
      have hr : s (y, fun p => .ofOption (m p)) - f w ∈ R :=
        .inr (.inr ⟨((y, fun p => .ofOption (m p)), x, y, l), by simp [hw]⟩)
      refine sub_le_sub_gap (hs hb) (hs (.lp hw hb hk hlm)) (gap _ hr _ (mem _)) ⟨d, hb, rfl⟩ ?_ ih
      rintro _ ⟨d', hb', rfl⟩ -
      exact ⟨_, .lp hw hb' hk hlm, map_sub f _ _⟩
    | @r0 p a d hd hb ih =>
      rw [← sub_zero (f d)]
      have hr : s (N.obs p, a) - 0 ∈ R := (sub_zero (s (N.obs p, a))).symm ▸ mem _
      refine sub_le_sub_gap (hs hb) (hs (.r0 hd hb)) (gap _ hr _ (mem _)) ⟨d, hb, rfl⟩ ?_ ih
      rintro _ ⟨d', hb', rfl⟩ hd'
      exact ⟨d', .r0 (hd.trans_le (hfm.le_iff_le.mp hd')) hb', (sub_zero _).symm⟩
    | @r3 p y a b d e hd ha hp h₁ h₂ ih₁ ih₂ =>
      have H : ∀ d' ∈ S (N.obs p, a), f d ≤ d' → ∀ e' ∈ S (y, b), f e ≤ e' → min d' e' ∈
          S (y, fun q => (a q).star (Function.update b p .none q)) := by
        rintro _ ⟨d', g₁, rfl⟩ hd' _ ⟨e', g₂, rfl⟩ -
        exact ⟨_, .r3 (hd.trans_le (hfm.le_iff_le.mp hd')) ha hp g₁ g₂, hfm.monotone.map_min⟩
      have hu := hs (.r3 hd ha hp h₁ h₂)
      rw [hfm.monotone.map_min]
      rcases le_total (s (N.obs p, a)) (s (y, b)) with hle | hle
      · exact min_le_sub_gap (hs h₁) (hs h₂) hu hle (gap _ (mem _) _ (mem _)) ⟨d, h₁, rfl⟩
          ⟨e, h₂, rfl⟩ H ih₁ ih₂
      · rw [min_comm]
        exact min_le_sub_gap (hs h₂) (hs h₁) hu hle (gap _ (mem _) _ (mem _)) ⟨e, h₂, rfl⟩
          ⟨d, h₁, rfl⟩ (fun e' g₂ he' d' g₁ hd' => min_comm d' e' ▸ H d' g₁ hd' e' g₂ he') ih₂ ih₁
  by_cases hm : s (x, a) ∈ S (x, a)
  · obtain ⟨d, hb, hd⟩ := hm
    exact ⟨d, hb, fun e he => hfm.le_iff_le.mp (hd ▸ (hs h₀).1 ⟨e, he, rfl⟩)⟩
  · have : s (x, a) ≤ s (x, a) - ε := (hs h₀).2 (Set.forall_mem_image.mpr fun _ hd => key hd hm)
    linarith

/-- There is a greatest one among the bounds of `x` whose q-label agrees with what is known. -/
private theorem exists_isGreatest_appl [Archimedean G] [Finite V] [Finite P]
    (hc : ¬ N.HasContradiction h) (x : V) (k : P → Option Bool) :
    ∃ d, IsGreatest {d | ∃ a, Appl a k ∧ N.Bound h x a d} d := by
  have hg : ∀ a, ∃ d, (∃ e, N.Bound h x a e) → IsGreatest {d | N.Bound h x a d} d := fun a => by
    by_cases ha : ∃ e, N.Bound h x a e
    · exact (exists_isGreatest_bound hc ha.choose_spec).imp fun _ hd _ => hd
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using hg
  obtain ⟨a, ⟨h₁, h₂⟩, h₃⟩ := Set.exists_max_image {a | Appl a k ∧ ∃ e, N.Bound h x a e} g
    (Set.toFinite _) ⟨fun _ => .none, fun _ _ _ => .inl rfl, 0, .init x⟩
  exact ⟨g a, ⟨a, h₁, (hg a h₂).1⟩, fun d ⟨b, hb, hd⟩ =>
    ((hg b ⟨d, hd⟩).2 hd).trans (h₃ b ⟨hb, d, hd⟩)⟩

/-! #### The order of execution -/

section Run

variable {next : (P → Option Bool) → Finset V → V} {s : P → Bool}

omit [DecidableEq P] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

open Classical in
/-- What is known in the scenario `s` once the time-points `E` have been executed. -/
private noncomputable def known (N : CSTN V P G) (s : P → Bool) (E : Finset V) : P → Option Bool :=
  fun p => if N.obs p ∈ E then some (s p) else none

private theorem known_eq_some {E : Finset V} {p : P} {b : Bool} :
    N.known s E p = some b ↔ N.obs p ∈ E ∧ s p = b := by
  by_cases h : N.obs p ∈ E <;> simp [known, h]

open Classical in
/-- The time-points executed in the first `n` steps, if `next` chooses each. -/
private noncomputable def run (N : CSTN V P G) (next : (P → Option Bool) → Finset V → V)
    (s : P → Bool) : ℕ → Finset V
  | 0 => ∅
  | n + 1 => insert (next (N.known s (run N next s n)) (run N next s n)) (run N next s n)

/-- The step in which `x` is executed. -/
private noncomputable def step (N : CSTN V P G) (next : (P → Option Bool) → Finset V → V)
    (s : P → Bool) (x : V) : ℕ := sInf {n | x ∈ N.run next s (n + 1)}

private theorem run_mono : Monotone (N.run next s) := by
  classical
  exact monotone_nat_of_le_succ fun n => Finset.subset_insert _ _

variable [Finite V] (hnext : ∀ k E, (∃ x, x ∉ E) → next k E ∉ E)
include hnext

private theorem exists_mem_run (x : V) : ∃ n, x ∈ N.run next s (n + 1) := by
  classical
  have := Fintype.ofFinite V
  by_contra! hx
  have key : ∀ n, n ≤ (N.run next s n).card := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hnext (N.known s (N.run next s n)) _ ⟨x, fun h => hx n (run_mono n.le_succ h)⟩
      rw [run, Finset.card_insert_of_notMem this]
      lia
  have h₁ := key (Fintype.card V + 1)
  have h₂ := Finset.card_le_univ (N.run next s (Fintype.card V + 1))
  lia

private theorem mem_run {x : V} {n : ℕ} : x ∈ N.run next s n ↔ N.step next s x < n := by
  constructor
  · intro hx
    cases n with
    | zero => simp [run] at hx
    | succ n => exact Nat.lt_succ_of_le (Nat.sInf_le hx)
  · exact fun hx => run_mono (Nat.succ_le_of_lt hx) <|
      Nat.sInf_mem (s := {n | x ∈ N.run next s (n + 1)}) (exists_mem_run hnext x)

private theorem next_step (x : V) : next (N.known s (N.run next s (N.step next s x)))
    (N.run next s (N.step next s x)) = x := by
  classical
  have h₁ : x ∉ N.run next s (N.step next s x) := by simp [mem_run hnext]
  have h₂ : x ∈ N.run next s (N.step next s x + 1) := by simp [mem_run hnext]
  rw [run, Finset.mem_insert] at h₂
  exact (h₂.resolve_right h₁).symm

private theorem step_injective : Function.Injective (N.step next s) := fun x y hxy => by
  rw [← next_step (N := N) (s := s) hnext x, ← next_step (N := N) (s := s) hnext y, hxy]

/-- If two scenarios agree on what is observed before `x`, the runs agree until then. -/
private theorem step_eq {s' : P → Bool} {x : V}
    (hs : ∀ p, N.step next s (N.obs p) < N.step next s x → s' p = s p) :
    N.step next s' x = N.step next s x ∧
      N.run next s' (N.step next s x) = N.run next s (N.step next s x) ∧
      N.known s' (N.run next s (N.step next s x)) =
        N.known s (N.run next s (N.step next s x)) := by
  classical
  have hk : ∀ n ≤ N.step next s x, N.known s' (N.run next s n) = N.known s (N.run next s n) := by
    intro n hn
    funext p
    by_cases ho : N.obs p ∈ N.run next s n
    · simp [known, ho, hs p (((mem_run hnext).mp ho).trans_le hn)]
    · simp [known, ho]
  have hr : ∀ n ≤ N.step next s x, N.run next s' n = N.run next s n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have hn := Nat.le_of_succ_le hn
      rw [run, run, ih hn, hk n hn]
  refine ⟨le_antisymm (Nat.lt_succ_iff.mp ((mem_run hnext).mp ?_)) (not_lt.mp fun hlt => ?_),
    hr _ le_rfl, hk _ le_rfl⟩
  · rw [run, hr _ le_rfl, hk _ le_rfl, next_step hnext]
    exact Finset.mem_insert_self _ _
  · have := (mem_run hnext).mpr hlt
    rw [hr _ le_rfl, mem_run hnext] at this
    exact lt_irrefl _ this

end Run

/-- If the rules give no contradiction, executing everything as early as possible is a viable
dynamic strategy. -/
private theorem isDynamicallyConsistent_of_not_hasContradiction [Archimedean G]
    [Finite V] (hN : Function.Injective N.obs) (hc : ¬ N.HasContradiction h) :
    N.IsDynamicallyConsistent h := by
  -- The greatest bound of a time-point that counts for what is known.
  have := Finite.of_injective N.obs hN
  have helb := exists_isGreatest_appl hc
  choose elb helb using helb
  have hnext : ∀ k (E : Finset V), ∃ y, (∃ x, x ∉ E) → y ∉ E ∧ ∀ x ∉ E, elb y k ≤ elb x k := by
    intro k E
    by_cases hE : ∃ x, x ∉ E
    · obtain ⟨y, h₁, h₂⟩ := Set.exists_min_image {x | x ∉ E} (elb · k) (Set.toFinite _) hE
      exact ⟨y, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨N.zero, fun h => absurd h hE⟩
  choose next hnext using hnext
  have hn := fun k E hE => (hnext k E hE).1
  let step := N.step next
  let E := fun s x => N.run next s (step s x)
  let time : (P → Bool) → V → G := fun s x => elb x (N.known s (E s x))
  -- When `x` is executed, all others that are left have a bound of at least its time.
  have hspread : ∀ s x y, step s x ≤ step s y → ∃ (l : P → Option Bool) (d : G), Sat s l ∧
      N.Bound h y (fun p => .ofOption (l p)) d ∧ time s x ≤ d := by
    intro s x y hxy
    have hx : ∀ z, z ∉ E s x ↔ step s x ≤ step s z := fun z => by
      rw [mem_run hn, not_lt]
    obtain ⟨l, d, h₁, h₂, h₃⟩ := spread (N := N) (h := h) (k := N.known s (E s x))
      (E := E s x) (m := time s x) (x := y)
      (fun p hp ho => by simp [known, Finset.mem_coe.mp ho] at hp)
      (fun z hz => by
        obtain ⟨a, h₁, h₂⟩ := (helb z (N.known s (E s x))).1
        have := (hnext (N.known s (E s x)) (E s x) ⟨z, hz⟩).2 z hz
        rw [next_step hn] at this
        exact ⟨a, _, h₁, h₂, this⟩)
      ((hx y).mpr hxy)
    exact ⟨l, d, fun p b hl => (known_eq_some.mp (h₁ p b hl)).2, h₂, h₃⟩
  have hle : ∀ s x (l : P → Option Bool) d, Sat s l → N.Bound h x (fun p => .ofOption (l p)) d →
      d ≤ time s x := fun s x l d hl hb => (helb x _).2 ⟨_, fun p b hp => by
    cases hlp : l p with
    | none => exact .inl rfl
    | some c => rw [← (known_eq_some.mp hp).2, hl p c hlp]; exact .inr rfl, hb⟩
  have hinit : ∀ s x, 0 ≤ time s x := fun s x =>
    hle s x (fun _ => none) 0 (by simp [Sat]) (.init _)
  have htime : ∀ s x y, step s x ≤ step s y → time s x ≤ time s y := fun s x y hxy => by
    obtain ⟨l, d, h₁, h₂, h₃⟩ := hspread s x y hxy
    exact h₃.trans (hle s y l d h₁ h₂)
  refine ⟨⟨time, fun s p => step s (N.obs p)⟩, ⟨fun s => ?_, hinit, fun s x => ?_,
    fun s x y l hl => ?_⟩, ⟨fun s p q hpq => hN (step_injective hn hpq), fun s p q hpq => ?_,
    fun s₁ s₂ x hx => ?_⟩⟩
  · obtain ⟨a, -, hb⟩ := (helb N.zero (N.known s (E s N.zero))).1
    exact le_antisymm (hb.le_zero_of_eq hc rfl) (hinit s _)
  · obtain ⟨a, -, hb⟩ := (helb x (N.known s (E s x))).1
    exact hb.le_horizon hc
  · cases hcon : N.con x y l with
    | top => simp
    | coe w =>
      obtain ⟨m, d, h₁, h₂, h₃⟩ := hspread s y y le_rfl
      have := hle s x (fun p => (l p).or (m p)) (d - w) (fun p b hp => by
        rcases Option.or_eq_some_iff.mp hp with h | ⟨-, h⟩
        exacts [hl p b h, h₁ p b h]) (.lp hcon h₂ (fun _ => rfl) fun p b c hb hc =>
          (hl p b hb).symm.trans (h₁ p c hc))
      exact_mod_cast h₃.trans (sub_le_iff_le_add.mp this)
  · exact lt_of_not_ge fun hle => absurd hpq (not_lt.mpr (htime s _ _ hle))
  · obtain ⟨h₁, h₂, h₃⟩ := step_eq (N := N) (s := s₁) (s' := s₂) (x := x) hn fun p hlt => by
      have hmem : (p, s₁ p) ∈ N.history ⟨time, fun s p => step s (N.obs p)⟩ (time s₁ x)
          (N.pos ⟨time, fun s p => step s (N.obs p)⟩ s₁ x) s₁ :=
        ⟨rfl, htime s₁ _ _ hlt.le, by
          refine lt_of_lt_of_le (b := (step s₁ x : ℕ∞)) (by exact_mod_cast hlt)
            (le_iInf₂ fun q hq => ?_)
          rw [← hq]⟩
      rw [hx] at hmem
      exact hmem.1.symm
    refine ⟨by simp only [time, E, step, h₁, h₂, h₃], ?_⟩
    unfold pos
    refine iInf_congr fun q => iInf_congr fun hq => ?_
    simp only [step, hq, h₁]

/-- **The rules are sound and complete.** A viable dynamic strategy within the horizon `h` exists if
and only if they give no contradiction. As in the source, every proposition has its own observation
and there are finitely many time-points. -/
theorem isDynamicallyConsistent_iff [Archimedean G] [Finite V] (hN : Function.Injective N.obs) :
    N.IsDynamicallyConsistent h ↔ ¬ N.HasContradiction h :=
  ⟨fun h => h.not_hasContradiction hN, isDynamicallyConsistent_of_not_hasContradiction hN⟩

end Completeness

/-! ### Examples -/

/-- Three observations, each of which comes at `1` or later for some results of the others, and at
`0` otherwise (Figure 2 of the source, p. 1326). None can come first. An earlier definition of
dynamic strategies allowed a strategy for this network. -/
private def circular : CSTN (Option (Fin 3)) (Fin 3) ℤ where
  zero := none
  obs := some
  con x y l :=
    if (x, y, l) = (some 0, none, ![none, some true, some false]) ∨
        (x, y, l) = (some 1, none, ![some true, none, some true]) ∨
        (x, y, l) = (some 2, none, ![some false, some false, none]) then ((-1 : ℤ) : WithTop ℤ)
    else if (x, y) = (none, some 0) ∧
          (l = ![none, some false, none] ∨ l = ![none, none, some true]) ∨
        (x, y) = (none, some 1) ∧
          (l = ![some false, none, none] ∨ l = ![none, none, some false]) ∨
        (x, y) = (none, some 2) ∧
          (l = ![some true, none, none] ∨ l = ![none, some true, none]) then 0
    else ⊤

/-- It has no strategy, whatever the horizon. -/
private example (h : ℤ) : ¬ circular.IsDynamicallyConsistent h := by
  have start : ∀ (i : Fin 3) (l : Fin 3 → Option Bool), circular.con (some i) none l = (-1 : ℤ) →
      circular.Bound h (some i) (fun p => .ofOption (l p)) 1 := fun i l hl =>
    .lp hl (.init (N := circular) (h := h) none) (m := fun _ => none) (by simp) (by simp)
  -- Remove the letters `p` and `i` from a bound for the observation `i`.
  have reduce : ∀ {p i : Fin 3} {a b c : Fin 3 → QLit}, a p = .none → b p ≠ .none →
      circular.Bound h (some p) a 1 → circular.Bound h (some i) b 1 →
      c = Function.update (fun q => (a q).star (Function.update b p .none q)) i .none →
      circular.Bound h (some i) c 1 := by
    rintro p i a b _ ha hb h₁ h₂ rfl
    have := Bound.r3 one_pos ha hb h₁ h₂
    rw [min_self] at this
    exact .r0 (N := circular) one_pos this
  have a₁ := start 0 ![none, some true, some false] (by decide)
  have b₁ := start 1 ![some true, none, some true] (by decide)
  have c₁ := start 2 ![some false, some false, none] (by decide)
  have a₂ := reduce (c := ![.none, .none, .unknown]) (by decide) (by decide) b₁ a₁ (by decide)
  have b₂ := reduce (c := ![.unknown, .none, .none]) (by decide) (by decide) c₁ b₁ (by decide)
  have c₂ := reduce (c := ![.none, .unknown, .none]) (by decide) (by decide) a₁ c₁ (by decide)
  have a₃ := reduce (c := ![.none, .unknown, .none]) (by decide) (by decide) c₂ a₂ (by decide)
  have a₄ := reduce (c := fun p => .ofOption (Option.none (α := Bool)))
    (by decide) (by decide) b₂ a₃ (by decide)
  refine fun hd => hd.not_hasContradiction (Option.some_injective _)
    ⟨![none, some false, none], 1, one_pos, ?_⟩
  exact .lp (N := circular) (l := ![none, some false, none]) (m := fun _ => none) (w := 0)
    (y := some 0) (by decide) a₄ (by simp) (by simp)

/-- The time-point `true` has to come before itself, by the infinitely small amount `(0, 1)`. -/
private def loop : CSTN Bool Empty (ℤ ×ₗ ℤ) where
  zero := false
  obs := Empty.elim
  con x y _ := if x = true ∧ y = true then (toLex (0, -1) : ℤ ×ₗ ℤ) else ⊤

/-- For times that are not Archimedean the rules are not complete. They only derive that `true`
comes at `(0, n)` or later for every `n`, and this is below the horizon `(1, 0)`. -/
private example : ¬ loop.IsDynamicallyConsistent (toLex (1, 0)) ∧
    ¬ loop.HasContradiction (toLex (1, 0)) := by
  constructor
  · rintro ⟨σ, hv, -⟩
    have := hv.meets Empty.elim true true Empty.elim fun p => p.elim
    simp only [loop, and_self, ite_true] at this
    have h : σ.time Empty.elim true ≤ σ.time Empty.elim true + toLex (0, -1) := by
      exact_mod_cast this
    have h' : (0 : ℤ ×ₗ ℤ) ≤ toLex (0, -1) := by simpa using h
    revert h'
    decide
  · have key : ∀ {x a d}, loop.Bound (toLex (1, 0)) x a d →
        (x = false → d ≤ 0) ∧ ∃ n : ℤ, d ≤ toLex (0, n) := by
      intro x a d hb
      induction hb with
      | init => exact ⟨fun _ => le_rfl, 0, le_rfl⟩
      | horizon _ ih =>
        obtain ⟨-, n, hn⟩ := ih
        have h : toLex (0, n) - toLex (1, 0) ≤ (0 : ℤ ×ₗ ℤ) := by
          change toLex ((0 : ℤ) - 1, n - 0) ≤ toLex (0, 0)
          rw [Prod.Lex.toLex_le_toLex]
          exact .inl (show (0 : ℤ) - 1 < 0 by decide)
        have := (sub_le_sub_right hn (toLex (1, 0))).trans h
        exact ⟨fun _ => this, 0, this⟩
      | @lp x y l m k w d hc _ _ _ ih =>
        obtain ⟨-, n, hn⟩ := ih
        by_cases hxy : x = true ∧ y = true
        · obtain ⟨rfl, rfl⟩ := hxy
          simp only [loop, and_self, ite_true] at hc
          have hc : toLex (0, -1) = w := by exact_mod_cast hc
          subst hc
          refine ⟨by simp, n + 1, (sub_le_sub_right hn _).trans (le_of_eq ?_)⟩
          change toLex ((0 : ℤ) - 0, n - (-1)) = toLex (0, n + 1)
          simp
        · simp [loop, hxy] at hc
      | r0 _ _ ih => exact ih
      | r3 _ _ _ _ _ _ ih =>
        exact ⟨fun h => (min_le_right _ _).trans (ih.1 h),
          ih.2.imp fun _ h => (min_le_right _ _).trans h⟩
    exact fun ⟨_, _, hd, hb⟩ => absurd hd (not_lt.mpr ((key hb).1 rfl))

end Cslib.Algorithms.TemporalNetworks.CSTN
