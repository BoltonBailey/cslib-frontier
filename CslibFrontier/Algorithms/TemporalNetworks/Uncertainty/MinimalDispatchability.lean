/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Dispatchability
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import CslibFrontier.Algorithms.TemporalNetworks.VeeWalk
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Minimum dispatchable networks with uncertain durations

A dispatchable network with uncertain durations can be executed by checking requirements and waits
between neighbouring time-points only (`Uncertainty.Dispatchability`). Every one of them adds such
checks, so there should be few. This file is about removing them one at a time until none can go.
In general the result need not be the smallest. The main theorem gives conditions under which it is:
it then has as few requirements and waits as any equivalent dispatchable network.

## Main definitions

* `ExtendedSTNU.IsEquivalent`: the same links, and for all durations the same schedules.
* `ExtendedSTNU.size`: the number of requirements between different time-points, and of waits, or
  `⊤` if there are infinitely many.
* `ExtendedSTNU.IsPart`: some requirements and waits are removed.
* `ExtendedSTNU.IsIrredundant`: dispatchable, and no smaller part is equivalent and
  dispatchable.
* `STNU.IsLinked`: joined by a chain of contingent links.
* `ExtendedSTNU.OnlyLinksFix`: for no durations are two time-points at a fixed distance from each
  other, unless they are linked.

## Main results

* `ExtendedSTNU.IsIrredundant.size_le`: for well-formed networks, if every link can take different
  durations and only links fix distances, an irredundant network is as small as every equivalent
  dispatchable network.
* `ExtendedSTNU.IsDispatchable.isIrredundant_iff`: it is enough to try each entry alone.
* `ExtendedSTNU.IsDispatchable.exists_isPart_isIrredundant`: every dispatchable network has an
  equivalent irredundant part.

## The proof

For known durations a network is dispatchable if every two joined time-points have a *vee-path*, a
shortest path of negative entries followed by nonnegative ones (`isDispatchable_iff_hasVeePaths`).
An entry can be removed if another vee-path does its work (`HasVees.of_vee`).

*The exchange step* (`Repairs.exchange`). Suppose that a network has vee-paths for all durations if
either of two different entries is added. Then it has them already. If not, fix durations for which
both entries are needed. Each is then on a shortest path between the ends of the other. So the
starts of the two entries are at a fixed distance from each other, and so are their ends. By
assumption links join them. If the entries are not between the same time-points, there is a link
that moves only the starts, or only the ends, apart when its duration changes. After such a change
one of the entries is longer than the path through the other, and not needed. The vee-path that
replaces it can be taken back to the first durations. After cutting repeated visits, each of its two
halves uses the start of the link at most once, and only one half gets longer, by at most the
change: the negative one if the first duration is shorter, the other if it is longer. So it does the
work of the entry there too. For two entries between the same time-points, one is a wait, and its
own link has this role.

*Counting.* Take an entry of an irredundant network `N` that an equivalent dispatchable network `M`
does not have. Without it, but with all entries of `M`, there are vee-paths. By the exchange step
the entries of `M` can be taken away one by one. In the end the entry has been removed from `N`,
which is not possible. So `M` has an entry in each place where `N` has one. This is for waits that
can end early. The others are the same as requirements (`regularize`).

## Differences from the source

[HunsbergerPosenato2024Minimal][HunsbergerPosenato2024Minimal] gives an algorithm for converting a
dispatchable network into an equivalent one with a minimal number of edges, and states that its
result is one (Definition 9, Algorithm 1, Theorem 6). This file is about the same question, but its
theorem is a different one.

* The algorithm is not formalized, nor are Theorems 5 and 6 about it. It changes some waits, adds
  *stand-in* edges and possibly others, removes the edges that are then unnecessary, and at the end
  the stand-ins and some waits. Here nothing is added, and each removal has to keep the network
  equivalent and dispatchable. The example with `noDeadline` shows why this has to be checked again
  for an entry that made others unnecessary.
* Theorem 6 states that the result has a minimal number of edges. Its proof argues that no single
  edge of the result can be removed. In general these are not the same: see the example with
  `oneDeadline`. Here they are, by the assumption `OnlyLinksFix`, which is not in the source. The
  other assumption, `N.lower k < N.upper k`, is part of the source's definition of a network
  (Definition 3). Whether it is needed is left open.
* The source does not define when two networks are equivalent. Here they have the same links, and
  the same schedules for all durations. The source may also move the edges of a link between
  time-points at a fixed distance from each other.
* An entry is needed if without it the network is not dispatchable or not equivalent. The source
  only mentions that it is not dispatchable.
* The activation of a link may be contingent. The source excludes this, without loss of generality.
* The two edges for the bounds of a link are not counted. Every equivalent network has them.
* Times are in any linearly ordered commutative group. The source has real numbers.
* There is no claim about running time.

## References

* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal], Definitions 3 and 9,
  Algorithm 1 and Theorems 5 and 6.
-/

namespace Cslib.Algorithms.TemporalNetworks

variable {V K G : Type*}

/-- Two time-points are linked if a chain of contingent links joins them, in any directions. -/
@[expose] public def STNU.IsLinked (N : STNU V K G) : V → V → Prop :=
  Relation.EqvGen fun x y => ∃ k, N.tgt k = x ∧ N.act k = y

namespace ExtendedSTNU

/-- `M` is `N` without some of its requirements and waits. -/
public structure IsPart (M N : ExtendedSTNU V K G) : Prop where
  act : M.act = N.act
  tgt : M.tgt = N.tgt
  lower : M.lower = N.lower
  upper : M.upper = N.upper
  req : ∀ i j, M.req i j = N.req i j ∨ M.req i j = ⊤
  wait : ∀ x k, M.wait x k = N.wait x k ∨ M.wait x k = ⊤

/-- The number of requirements between different time-points, and of waits. It is `⊤` if there
are infinitely many. The links are not counted. -/
@[expose] public noncomputable def size (N : ExtendedSTNU V K G) : ℕ∞ :=
  {p : V × V | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤}.encard + {p : V × K | N.wait p.1 p.2 ≠ ⊤}.encard

section Definitions

variable [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V]

/-- `N` and `M` have the same links, and for all durations the same schedules. -/
public structure IsEquivalent (N M : ExtendedSTNU V K G) : Prop where
  act : M.act = N.act
  tgt : M.tgt = N.tgt
  lower : M.lower = N.lower
  upper : M.upper = N.upper
  schedules : ∀ ω, N.IsSituation ω → ∀ s : V → G,
    (∀ i j, (s j : WithTop G) ≤ s i + M.projection ω i j) ↔
      ∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j

/-- `N` is dispatchable, and removing entries from it does not give a smaller dispatchable network
that is equivalent. It is enough to look at one entry at a time
(`IsDispatchable.isIrredundant_iff`). -/
@[expose] public def IsIrredundant (N : ExtendedSTNU V K G) : Prop :=
  N.IsDispatchable ∧
    ∀ M : ExtendedSTNU V K G, M.IsPart N → N.IsEquivalent M → M.IsDispatchable → N.size ≤ M.size

/-- Whatever the durations are, two time-points can only be at a fixed distance from each other if
they are linked. -/
@[expose] public def OnlyLinksFix (N : ExtendedSTNU V K G) : Prop :=
  ∀ ω, N.IsSituation ω → ∀ i j, ¬ N.IsLinked i j → ∀ a : G,
    ∃ s : V → G, (∀ u v, (s v : WithTop G) ≤ s u + N.projection ω u v) ∧ s j ≠ s i + a

end Definitions

end ExtendedSTNU

variable [AddCommGroup G] [LinearOrder G]

/-! ### Changing one duration -/

open VeeWalk

section

variable [IsOrderedAddMonoid G] {C C' d : V → V → WithTop G} {x y z i j : V} {a b c w : G}

section Projection
open ExtendedSTNU
variable [Fintype K] [DecidableEq V] {M : ExtendedSTNU V K G} {ω ω' : K → G} {k : K}

private theorem projection_nonneg_iff (hω : ∀ k, 0 < ω k) :
    0 ≤ M.projection ω x y ↔ 0 ≤ M.req x y ∧ ∀ k, M.act k = y → M.tgt k ≠ x ∧ 0 ≤ M.wait x k := by
  rw [show (0 : WithTop G) = ((0 : G) : WithTop G) from rfl, le_projection_iff]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have h := hω k
  have h₁ : ¬ ((0 : G) : WithTop G) ≤ ((-ω k : G) : WithTop G) := by
    norm_cast; exact not_le.mpr (neg_lt_zero.mpr h)
  have h₂ : ((0 : G) : WithTop G) ≤ (ω k : WithTop G) := by exact_mod_cast h.le
  simp only [h₂, h₁, le_sup_iff, or_false, implies_true, true_and]

private theorem projection_neg_iff (hω : ∀ k, 0 < ω k) (hω' : ∀ k, 0 < ω' k) :
    M.projection ω x y < 0 ↔ M.projection ω' x y < 0 := by
  rw [← not_le, ← not_le, projection_nonneg_iff hω, projection_nonneg_iff hω']

/-- Vee-paths after one duration has changed. -/
private theorem vee_projection (hω : ∀ k, 0 < ω k) (hω' : ∀ k, 0 < ω' k)
    (hk : ∀ l, l ≠ k → ω' l = ω l) (hd : IsRef d) (hC : ∀ i j, d i j ≤ M.projection ω' i j)
    (h : Vee (M.projection ω') x y w) :
    Vee (M.projection ω) x y (w + |ω' k - ω k|) ∧
      (y = M.act k → ω' k ≤ ω k → Vee (M.projection ω) x y w) := by
  have key : ∀ {x z : V} {c b : G}, M.projection ω' x z = c → (∀ l, ω' l ≤ c → M.act l = x →
      M.tgt l = z → ω l ≤ b) → (∀ l, M.act l = z → -ω' l ≤ c → -ω l ≤ b) → c ≤ b →
      ∃ c' : G, M.projection ω x z = c' ∧ c' ≤ b := by
    intro x z c b hc h₁ h₂ hcb
    have hcb' : (c : WithTop G) ≤ b := by exact_mod_cast hcb
    refine WithTop.le_coe_iff.mp (projection_le_coe_iff.mpr ?_)
    rcases projection_le_coe_iff.mp hc.le with h | ⟨l, ⟨ha, ht, h⟩ | ⟨ha, ⟨ht, h⟩ | h⟩⟩
    · exact .inl (h.trans hcb')
    · exact .inr ⟨l, .inl ⟨ha, ht, h₁ l h ha ht⟩⟩
    · exact .inr ⟨l, .inr ⟨ha, .inl ⟨ht, h₂ l ha h⟩⟩⟩
    · obtain ⟨hw, h⟩ := sup_le_iff.mp h
      exact .inr ⟨l, .inr ⟨ha, .inr (sup_le (hw.trans hcb')
        (by exact_mod_cast h₂ l ha (by exact_mod_cast h)))⟩⟩
  have sgn : ∀ {x z : V} {c c' : G}, M.projection ω' x z = c → M.projection ω x z = c' →
      (c < 0 ↔ c' < 0) := fun {x z c c'} h h' => by
    have := projection_neg_iff (M := M) (x := x) (y := z) hω' hω
    rw [h, h'] at this
    exact_mod_cast this
  have h₁ : 0 ≤ max (ω' k - ω k) 0 := le_max_right _ _
  have h₂ : 0 ≤ max (ω k - ω' k) 0 := le_max_right _ _
  have h₃ : max (ω' k - ω k) 0 + max (ω k - ω' k) 0 = |ω' k - ω k| := by
    rcases le_total (ω k) (ω' k) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      grind
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      grind
  have up : ∀ l, -ω l ≤ -ω' l + max (ω' k - ω k) 0 := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simp [hk l hl]
  have down : ∀ l, ω l ≤ ω' l + max (ω k - ω' k) 0 := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simp [hk l hl]
  have := Vee.transfer (C' := M.projection ω) (t := M.act k) h₁ h₂ hd hC
    (fun x z c hc hc0 => ?_) (fun x z c hc hc0 => ?_) h
  · exact ⟨this.1.mono_right (by grind), fun hy h' => (this.2 hy).mono_right (by grind)⟩
  · have hpos : ∀ l, ω' l ≤ c → M.act l = x → M.tgt l = z → ω l ≤ c := fun l h _ _ =>
      absurd (hω' l) (by grind)
    by_cases hz : z = M.act k
    · obtain ⟨c', g₁, g₂⟩ := key (b := c + max (ω' k - ω k) 0) hc
        (fun l h h' h'' => (hpos l h h' h'').trans (by grind))
        (fun l _ h => (up l).trans (by grind)) (by grind)
      exact ⟨c', g₁, (sgn hc g₁).mp hc0, .inr ⟨hz, g₂⟩⟩
    · obtain ⟨c', g₁, g₂⟩ := key (b := c) hc hpos
        (fun l ha h => hk l (by rintro rfl; exact hz ha.symm) ▸ h) le_rfl
      exact ⟨c', g₁, (sgn hc g₁).mp hc0, .inl g₂⟩
  · have hneg : ∀ l, M.act l = x → -ω' l ≤ c → -ω l ≤ c := fun l _ _ => by
      have := hω l
      grind
    by_cases hz : z = M.act k
    · obtain ⟨c', g₁, g₂⟩ := key (b := c + max (ω k - ω' k) 0) hc
        (fun l h _ _ => (down l).trans (by grind))
        (fun l h h' => (hneg l h h').trans (by grind)) (by grind)
      exact ⟨c', g₁, by grind, .inr ⟨hz, g₂⟩⟩
    · obtain ⟨c', g₁, g₂⟩ := key (b := c) hc
        (fun l h ha _ => hk l (by rintro rfl; exact hz ha.symm) ▸ h) hneg le_rfl
      exact ⟨c', g₁, by grind, .inl g₂⟩
end Projection

/-! ### Links -/

section Links
variable {N : STNU V K G} {ω ω' : K → G} {d' : V → V → WithTop G} {k : K}

/-- From the end of a link to its start. -/
private def Up (N : STNU V K G) (x y : V) : Prop := ∃ k, N.tgt k = x ∧ N.act k = y

/-- The distances `d` respect the durations `ω`. -/
private structure Follows (N : STNU V K G) (ω : K → G) (d : V → V → WithTop G) : Prop where
  pos : ∀ k, 0 < ω k
  act_tgt : ∀ k, d (N.act k) (N.tgt k) ≤ ω k
  tgt_act : ∀ k, d (N.tgt k) (N.act k) ≤ ((-ω k : G) : WithTop G)

private theorem Follows.shift (h : Follows N ω d) (h' : Follows N ω' d')
    (hd : IsRef d) (hd' : IsRef d') {f : V → G} (hf : ∀ k, f (N.tgt k) - f (N.act k) = ω' k - ω k)
    (hxy : N.IsLinked x y) :
    ∃ a : G, d x y ≤ a ∧ d y x ≤ ((-a : G) : WithTop G) ∧
      d' x y ≤ ((a + (f y - f x) : G) : WithTop G) ∧
      d' y x ≤ ((-(a + (f y - f x)) : G) : WithTop G) := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨k, rfl, rfl⟩ := hxy
    have := hf k
    refine ⟨-ω k, h.tgt_act k, by simpa using h.act_tgt k, ?_, ?_⟩
    · rw [show -ω k + (f (N.act k) - f (N.tgt k)) = -ω' k by grind]; exact h'.tgt_act k
    · rw [show -(-ω k + (f (N.act k) - f (N.tgt k))) = ω' k by grind]; exact h'.act_tgt k
  | refl x =>
    exact ⟨0, by simp [hd.self], by simp [hd.self], by simp [hd'.self], by simp [hd'.self]⟩
  | symm x y _ ih =>
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨-a, h₂, by simpa using h₁, ?_, ?_⟩
    · rw [show -a + (f x - f y) = -(a + (f y - f x)) by grind]; exact h₄
    · rw [show -(-a + (f x - f y)) = a + (f y - f x) by grind]; exact h₃
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih₁
    obtain ⟨b, g₁, g₂, g₃, g₄⟩ := ih₂
    refine ⟨a + b, hd.le_add h₁ g₁, ?_, ?_, ?_⟩
    · rw [show -(a + b) = -b + -a by grind]; exact hd.le_add g₂ h₂
    · rw [show a + b + (f z - f x) = (a + (f y - f x)) + (b + (f z - f y)) by grind]
      exact hd'.le_add h₃ g₃
    · rw [show -(a + b + (f z - f x)) = -(b + (f z - f y)) + -(a + (f y - f x)) by grind]
      exact hd'.le_add g₄ h₄

private theorem Follows.le_zero (h : Follows N ω d) (hd : IsRef d)
    (hxy : Relation.ReflTransGen (Up N) x y) : d x y ≤ ((0 : G) : WithTop G) := by
  induction hxy with
  | refl => simp [hd.self]
  | tail _ h' ih =>
    obtain ⟨k, rfl, rfl⟩ := h'
    refine (hd.le_add ih (h.tgt_act k)).trans ?_
    have := h.pos k
    exact_mod_cast (by grind : 0 + -ω k ≤ 0)

private theorem Follows.not_up (h : Follows N ω d) (hd : IsRef d) (k : K) :
    ¬ Relation.ReflTransGen (Up N) (N.act k) (N.tgt k) := fun h' => by
  have := hd.nonneg_add (h.le_zero hd h') (h.tgt_act k)
  have := h.pos k
  grind

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem up_iff (ht : Function.Injective N.tgt) (hky : N.tgt k ≠ y) :
    Relation.ReflTransGen (Up N) (N.tgt k) y ↔ Relation.ReflTransGen (Up N) (N.act k) y := by
  refine ⟨fun h => ?_, fun h => .head ⟨k, rfl, rfl⟩ h⟩
  rcases h.cases_head with h | ⟨z, ⟨l, hl, rfl⟩, h⟩
  · exact absurd h hky
  · rwa [ht hl] at h

/-- The part of the network that moves with the end of `k`. -/
private theorem Follows.moved (h : Follows N ω d) (hd : IsRef d) (ht : Function.Injective N.tgt)
    [DecidablePred fun x => Relation.ReflTransGen (Up N) x (N.tgt k)]
    (hk : ∀ l, l ≠ k → ω' l = ω l) (l : K) :
    (if Relation.ReflTransGen (Up N) (N.tgt l) (N.tgt k) then ω' k - ω k else 0) -
      (if Relation.ReflTransGen (Up N) (N.act l) (N.tgt k) then ω' k - ω k else 0) =
        ω' l - ω l := by
  by_cases hl : l = k
  · subst hl
    simp [h.not_up hd l, Relation.ReflTransGen.refl]
  · rw [hk l hl, sub_self]
    simp [up_iff ht fun e => hl (ht e)]

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Linked time-points lead to the same time-points that do not end a link. -/
private theorem up_iff_of_isLinked (ht : Function.Injective N.tgt) (hxy : N.IsLinked x y) {r : V}
    (hr : ∀ k, N.tgt k ≠ r) :
    Relation.ReflTransGen (Up N) x r ↔ Relation.ReflTransGen (Up N) y r := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨k, rfl, rfl⟩ := hxy
    exact up_iff ht (hr k)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem Follows.separate (h : Follows N ω d) (hd : IsRef d) (ht : Function.Injective N.tgt)
    (hxy : N.IsLinked x y) (hne : x ≠ y) : ∃ k, ¬ (Relation.ReflTransGen (Up N) x (N.tgt k) ↔
      Relation.ReflTransGen (Up N) y (N.tgt k)) := by
  by_contra! hall
  have stay : ∀ {a b}, (∀ k, N.tgt k ≠ a) → Relation.ReflTransGen (Up N) a b → a = b := by
    intro a b ha hab
    rcases hab.cases_head with h | ⟨_, ⟨k, hk, -⟩, -⟩
    · exact h
    · exact absurd hk (ha k)
  by_cases hx : ∃ k, N.tgt k = x <;> by_cases hy : ∃ k, N.tgt k = y
  · obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hx, hy
    have h₁ := (hall k).mp .refl
    have h₂ := (hall l).mpr .refl
    have h₃ := (up_iff ht (y := N.tgt l) hne).mp h₂
    exact h.not_up hd k (h₃.trans h₁)
  · obtain ⟨k, rfl⟩ := hx
    push Not at hy
    exact hne (stay hy ((hall k).mp .refl)).symm
  · obtain ⟨k, rfl⟩ := hy
    push Not at hx
    exact hne (stay hx ((hall k).mpr .refl))
  · push Not at hx hy
    exact hne (stay hx ((up_iff_of_isLinked ht hxy hy).mpr .refl))

/-- Linked time-points are joined by a vee-path of links. -/
private theorem Follows.vee [Finite V] (h : Follows N ω d) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (h₁ : ∀ k, C (N.act k) (N.tgt k) ≤ ω k)
    (h₂ : ∀ k, C (N.tgt k) (N.act k) ≤ ((-ω k : G) : WithTop G)) (ht : Function.Injective N.tgt)
    (hxy : N.IsLinked x y) (hw : d x y = w) : Vee C x y w := by
  have eq₁ : ∀ k, C (N.act k) (N.tgt k) = ω k := fun k => by
    obtain ⟨c, hc, hck⟩ := WithTop.le_coe_iff.mp (h₁ k)
    have := hd.nonneg_add ((hC _ _).trans_eq hc) (h.tgt_act k)
    rw [hc, show c = ω k by grind]
  have eq₂ : ∀ k, C (N.tgt k) (N.act k) = ((-ω k : G) : WithTop G) := fun k => by
    obtain ⟨c, hc, hck⟩ := WithTop.le_coe_iff.mp (h₂ k)
    have := hd.nonneg_add (h.act_tgt k) ((hC _ _).trans_eq hc)
    rw [hc, show c = -ω k by grind]
  have walk : ∀ {x r}, Relation.ReflTransGen (Up N) x r → ∃ a : G, Walk C (· < 0) x r a ∧
      Walk (fun i j => C j i) (0 ≤ ·) x r (-a) ∧ d r x ≤ ((-a : G) : WithTop G) ∧
      d x r ≤ (a : WithTop G) := by
    intro x r hxr
    induction hxr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .nil _, by simpa using Walk.nil _, by simp [hd.self], by simp [hd.self]⟩
    | head h' _ ih =>
      obtain ⟨k, rfl, rfl⟩ := h'
      obtain ⟨a, g₁, g₂, g₃, g₄⟩ := ih
      have := h.pos k
      refine ⟨-ω k + a, .cons (eq₂ k) (by grind) g₁, ?_, ?_, hd.le_add (h.tgt_act k) g₄⟩
      · rw [show -(-ω k + a) = ω k + -a by grind]
        exact .cons (eq₁ k) this.le g₂
      · rw [show -(-ω k + a) = -a + ω k by grind]
        exact hd.le_add g₃ (h.act_tgt k)
  obtain ⟨r, hr, hroot⟩ : ∃ r, Relation.ReflTransGen (Up N) x r ∧ ∀ k, N.tgt k ≠ r := by
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image {r | Relation.ReflTransGen (Up N) x r}
      (fun r => {q | Relation.ReflTransGen (Up N) r q}.ncard) (Set.toFinite _) ⟨x, .refl⟩
    refine ⟨r, hr, ?_⟩
    rintro k rfl
    refine absurd (hmin (N.act k) (hr.tail ⟨k, rfl, rfl⟩)) (not_le.mpr (Set.ncard_lt_ncard ?_))
    exact ⟨fun q hq => .head ⟨k, rfl, rfl⟩ hq, fun hs => h.not_up hd k (hs .refl)⟩
  have hyr := (up_iff_of_isLinked ht hxy hroot).mp hr
  obtain ⟨a, a₁, -, a₃, -⟩ := walk hr
  obtain ⟨b, -, b₂, -, b₄⟩ := walk hyr
  have := hd.nonneg_add (hd.le_add a₃ hw.le) b₄
  exact ⟨r, a, -b, a₁, b₂, by grind⟩

/-- If `i` is linked to `u` and `v` to `j`, but `i` not to `j`, then some link moves exactly one of
the two pairs apart. -/
private theorem Follows.exists_separating {u v : V} (h : Follows N ω d) (hd : IsRef d)
    (ht : Function.Injective N.tgt) (li : N.IsLinked i u) (lj : N.IsLinked v j)
    (hij : ¬ N.IsLinked i j) (hne : ¬ (i = u ∧ v = j)) :
    ∃ k, (j = N.act k → Relation.ReflTransGen (Up N) v (N.tgt k)) ∧
      (v = N.act k → Relation.ReflTransGen (Up N) j (N.tgt k)) ∧
      ∀ (f : V → G) (δ : G), (∀ x, Relation.ReflTransGen (Up N) x (N.tgt k) → f x = δ) →
        (∀ x, ¬ Relation.ReflTransGen (Up N) x (N.tgt k) → f x = 0) →
        f u - f i + (f j - f v) = δ ∨ f u - f i + (f j - f v) = -δ := by
  obtain ⟨k, hk⟩ : ∃ k, ¬ ((Relation.ReflTransGen (Up N) i (N.tgt k) ↔
      Relation.ReflTransGen (Up N) u (N.tgt k)) ∧ (Relation.ReflTransGen (Up N) v (N.tgt k) ↔
        Relation.ReflTransGen (Up N) j (N.tgt k))) := by
    by_cases h₃ : i = u
    · obtain ⟨k, hk⟩ := h.separate hd ht lj fun h₄ => hne ⟨h₃, h₄⟩
      exact ⟨k, fun h => hk h.2⟩
    · obtain ⟨k, hk⟩ := h.separate hd ht li h₃
      exact ⟨k, fun h => hk h.1⟩
  have up_linked : ∀ {x y}, Relation.ReflTransGen (Up N) x y → N.IsLinked x y := fun h => by
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  have far : ∀ {x y}, x = i ∨ x = u → y = j ∨ y = v → ¬ N.IsLinked x y := by
    intro x y hx hy hxy
    have h₃ : N.IsLinked i x := by rcases hx with rfl | rfl; exacts [.refl _, li]
    have h₄ : N.IsLinked y j := by rcases hy with rfl | rfl; exacts [.refl _, lj]
    exact hij (.trans _ _ _ h₃ (.trans _ _ _ hxy h₄))
  have apart : ∀ {x y}, x = i ∨ x = u → y = j ∨ y = v → Relation.ReflTransGen (Up N) x (N.tgt k) →
      ¬ Relation.ReflTransGen (Up N) y (N.tgt k) := fun hx hy h₁ h₂ =>
    far hx hy (.trans _ _ _ (up_linked h₁) (.symm _ _ (up_linked h₂)))
  have start : ∀ {x y}, x = i ∨ x = u → y = j ∨ y = v → y = N.act k →
      ¬ Relation.ReflTransGen (Up N) x (N.tgt k) := fun hx hy h₁ h₂ =>
    far hx hy (h₁ ▸ .trans _ _ _ (up_linked h₂) (.rel _ _ ⟨k, rfl, rfl⟩))
  have a₁ := apart (.inl rfl) (.inl rfl)
  have a₂ := apart (.inl rfl) (.inr rfl)
  have a₃ := apart (.inr rfl) (.inl rfl)
  have a₄ := apart (.inr rfl) (.inr rfl)
  have hnot := h.not_up hd k
  refine ⟨k, fun hj => ?_, fun hv => ?_, fun f δ f₁ f₂ => ?_⟩
  · have := start (.inl rfl) (.inl rfl) hj
    have := start (.inr rfl) (.inl rfl) hj
    rw [← hj] at hnot
    tauto
  · have := start (.inl rfl) (.inr rfl) hv
    have := start (.inr rfl) (.inr rfl) hv
    rw [← hv] at hnot
    tauto
  · -- The pair that `k` does not separate moves together, and exactly one end of the other moves.
    have hi := f₁ i
    have hi' := f₂ i
    have hu := f₁ u
    have hu' := f₂ u
    have hv := f₁ v
    have hv' := f₂ v
    have hj := f₁ j
    have hj' := f₂ j
    grind
end Links

/-! ### Changing one entry -/

section Exchange
open ExtendedSTNU
variable [Fintype K] [DecidableEq V] {N : STNU V K G}

/-- The places of a requirement or a wait. -/
private abbrev Slot (V K : Type*) := (V × V) ⊕ (V × K)

/-- The links of `N`, with the requirements and waits `c`. -/
private def net (N : STNU V K G) (c : Slot V K → WithTop G) : ExtendedSTNU V K G where
  toSTNU := { N with req := fun i j => c (.inl (i, j)) }
  wait x k := c (.inr (x, k))

/-- Where an entry starts. -/
private def src : Slot V K → V := Sum.elim Prod.fst Prod.fst

/-- Where an entry ends. -/
private def dst (N : STNU V K G) : Slot V K → V := Sum.elim Prod.snd fun p => N.act p.2

/-- What the entry `r` at `e` contributes to a projection. -/
private def val (ω : K → G) (r : WithTop G) : Slot V K → WithTop G :=
  Sum.elim (fun _ => r) fun p => r ⊔ ((-ω p.2 : G) : WithTop G)

variable {c : Slot V K → WithTop G} {e g : Slot V K} {r t : WithTop G}
  {ω ω' : K → G} {dd : (K → G) → V → V → WithTop G} {k : K} {ε γ : G}

omit [IsOrderedAddMonoid G] in
private theorem le_net {b : WithTop G} : b ≤ (net N c).projection ω x y ↔
    (∀ e : Slot V K, src e = x → dst N e = y → b ≤ val ω (c e) e) ∧
      ∀ k, (N.act k = x → N.tgt k = y → b ≤ ω k) ∧
        (N.act k = y → N.tgt k = x → b ≤ ((-ω k : G) : WithTop G)) := by
  rw [le_projection_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun k => ⟨(h₂ k).1, fun h => ((h₂ k).2 h).1⟩⟩
    rintro (⟨i, j⟩ | ⟨i, k⟩) rfl rfl
    · exact h₁
    · exact ((h₂ k).2 rfl).2
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁ (.inl (x, y)) rfl rfl,
      fun k => ⟨(h₂ k).1, fun h => ⟨(h₂ k).2 h, h₁ (.inr (x, k)) rfl h⟩⟩⟩

omit [IsOrderedAddMonoid G] in
private theorem net_mono {c' : Slot V K → WithTop G} (h : ∀ e, c' e ≤ c e) :
    (net N c').projection ω x y ≤ (net N c).projection ω x y := by
  refine le_net.mpr ⟨fun e h₁ h₂ => ((le_net.mp le_rfl).1 e h₁ h₂).trans ?_, (le_net.mp le_rfl).2⟩
  rcases e with e | e
  · exact h _
  · exact sup_le_sup_right (h _) _

variable [DecidableEq K]

omit [IsOrderedAddMonoid G] in
private theorem net_update_of_ne (h : ¬ (x = src e ∧ y = dst N e)) :
    (net N c).projection ω x y = (net N (Function.update c e r)).projection ω x y := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_net, le_net]
  refine and_congr_left fun _ => forall_congr' fun f => ?_
  by_cases hf : f = e
  · subst hf
    exact iff_of_true (fun h₁ h₂ => absurd ⟨h₁.symm, h₂.symm⟩ h)
      fun h₁ h₂ => absurd ⟨h₁.symm, h₂.symm⟩ h
  · rw [Function.update_of_ne hf]

omit [IsOrderedAddMonoid G] in
private theorem net_update_le :
    (net N (Function.update c e r)).projection ω (src e) (dst N e) ≤ val ω r e := by
  have := (le_net.mp (le_refl
    ((net N (Function.update c e r)).projection ω (src e) (dst N e)))).1 e rfl rfl
  rwa [Function.update_self] at this

omit [IsOrderedAddMonoid G] in
private theorem min_le_net_update : (net N c).projection ω (src e) (dst N e) ⊓ val ω r e ≤
    (net N (Function.update c e r)).projection ω (src e) (dst N e) := by
  refine le_net.mpr ⟨fun f h₁ h₂ => ?_, fun k => ?_⟩
  · by_cases hf : f = e
    · subst hf; rw [Function.update_self]; exact inf_le_right
    · rw [Function.update_of_ne hf]
      exact inf_le_left.trans ((le_net.mp le_rfl).1 f h₁ h₂)
  · exact ⟨fun h₁ h₂ => inf_le_left.trans (((le_net.mp le_rfl).2 k).1 h₁ h₂),
      fun h₁ h₂ => inf_le_left.trans (((le_net.mp le_rfl).2 k).2 h₁ h₂)⟩

/-! ### The exchange step -/

/-- What is known about the links and the distances `dd ω` for the durations `ω`. -/
private structure Setting (N : STNU V K G) (dd : (K → G) → V → V → WithTop G) : Prop where
  pos : ∀ k, 0 < N.lower k
  lt : ∀ k, N.lower k < N.upper k
  inj : Function.Injective N.tgt
  ref : ∀ ω, N.IsSituation ω → IsRef (dd ω)
  linked : ∀ ω, N.IsSituation ω → ∀ i j (a : G), dd ω i j ≤ a →
    dd ω j i ≤ ((-a : G) : WithTop G) → N.IsLinked i j

/-- Lowering the entry of `c` at `e` to `r` gives the network vee-paths. -/
private structure Repairs (N : STNU V K G) (dd : (K → G) → V → V → WithTop G)
    (c : Slot V K → WithTop G) (e : Slot V K) (r : WithTop G) : Prop where
  le : r ≤ c e
  low : ∀ ω, N.IsSituation ω → ∀ i j,
    dd ω i j ≤ (net N (Function.update c e r)).projection ω i j
  good : ∀ ω, N.IsSituation ω → HasVees ((net N (Function.update c e r)).projection ω) (dd ω)
  regular : ∀ x k, e = .inr (x, k) → r < ((-N.lower k : G) : WithTop G)

omit [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] [DecidableEq K] in
private theorem Setting.situation_pos (S : Setting N dd) (hω : N.IsSituation ω) (k : K) :
    0 < ω k := (S.pos k).trans_le (hω k).1

omit [IsOrderedAddMonoid G] in
private theorem Repairs.update_le (h : Repairs N dd c e r) (i j : V) :
    (net N (Function.update c e r)).projection ω i j ≤ (net N c).projection ω i j :=
  net_mono fun f => by
    by_cases hf : f = e
    · subst hf; simpa using h.le
    · rw [Function.update_of_ne hf]

omit [IsOrderedAddMonoid G] in
private theorem Repairs.low_base (h : Repairs N dd c e r) (hω : N.IsSituation ω) (i j : V) :
    dd ω i j ≤ (net N c).projection ω i j := (h.low ω hω i j).trans (h.update_le i j)

/-- If the entry at `e` is needed, it is a shortest path and the only vee-path of its weight. -/
private theorem Repairs.needed (h : Repairs N dd c e r) (S : Setting N dd)
    (hω : N.IsSituation ω) (hn : ¬ HasVees ((net N c).projection ω) (dd ω)) :
    ∃ ε : G, val ω r e = ε ∧ dd ω (src e) (dst N e) = ε ∧
      ¬ Vee ((net N c).projection ω) (src e) (dst N e) ε := by
  have hlt : val ω r e < (net N c).projection ω (src e) (dst N e) := by
    by_contra! hge
    refine hn ?_
    suffices h' : (net N c).projection ω = (net N (Function.update c e r)).projection ω from
      h' ▸ h.good ω hω
    funext x y
    by_cases hxy : x = src e ∧ y = dst N e
    · obtain ⟨rfl, rfl⟩ := hxy
      exact le_antisymm ((le_inf le_rfl hge).trans min_le_net_update) (h.update_le _ _)
    · exact net_update_of_ne hxy
  obtain ⟨ε, hε⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  have heq : (net N (Function.update c e r)).projection ω (src e) (dst N e) = ε := by
    rw [hε]
    exact le_antisymm net_update_le ((le_inf hlt.le le_rfl).trans min_le_net_update)
  obtain ⟨h₁, h₂⟩ := (h.good ω hω).of_not_hasVees heq (S.ref ω hω) (h.low ω hω)
    (fun x y => net_update_of_ne) (h.low_base hω) hn
  exact ⟨ε, hε.symm, h₁, h₂⟩

/-- If for other durations the entry at `e` is not needed, the vee-path that replaces it there does
the work of the entry for the first durations too. -/
private theorem Repairs.absurd_of_shorter (h : Repairs N dd c e r) (S : Setting N dd)
    (hω : N.IsSituation ω) (hω' : N.IsSituation ω') (hk : ∀ l, l ≠ k → ω' l = ω l)
    (hv : ¬ Vee ((net N c).projection ω) (src e) (dst N e) ε) {b : G}
    (hb : dd ω' (src e) (dst N e) ≤ (b : WithTop G)) (hlt : (b : WithTop G) < val ω' r e)
    (hbε : b + |ω' k - ω k| ≤ ε ∨ b ≤ ε ∧ dst N e = N.act k ∧ ω' k ≤ ω k) : False := by
  have hG : HasVees ((net N c).projection ω') (dd ω') := by
    by_contra hn
    obtain ⟨ε', h₁, h₂, -⟩ := h.needed S hω' hn
    rw [h₂, ← h₁] at hb
    exact absurd hlt (not_lt.mpr hb)
  obtain ⟨v, hv', hvb⟩ := WithTop.le_coe_iff.mp hb
  have := vee_projection (S.situation_pos hω) (S.situation_pos hω') hk (S.ref ω' hω')
    (h.low_base hω') (hG _ _ v hv')
  rcases hbε with h | ⟨h, h₁, h₂⟩
  · exact hv (this.1.mono_right (by grind))
  · exact hv ((this.2 h₁ h₂).mono_right (hvb.trans h))

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
private theorem isSituation_update (hω : N.IsSituation ω) {s : G} (h₁ : N.lower k ≤ s)
    (h₂ : s ≤ N.upper k) : N.IsSituation (Function.update ω k s) := by
  intro l
  by_cases hl : l = k
  · subst hl; simpa using ⟨h₁, h₂⟩
  · simpa [hl] using hω l

/-- Two different entries between the same time-points, one of them a wait, are not both needed. -/
private theorem Repairs.absurd_of_parallel {x : V} (S : Setting N dd)
    (h : Repairs N dd c (.inr (x, k)) r) (h' : Repairs N dd c g t) (hω : N.IsSituation ω)
    (hsrc : src g = x) (hdst : dst N g = N.act k) (hg : ∀ y, g ≠ .inr (y, k))
    (hvr : val ω r (.inr (x, k) : Slot V K) = ε) (hvt : val ω t g = ε)
    (hv : ¬ Vee ((net N c).projection ω) x (N.act k) ε) : False := by
  have hreg := h.regular x k rfl
  have hoth : ∀ s l, l ≠ k → Function.update ω k s l = ω l := fun s l hl => by simp [hl]
  have hvg : ∀ s, val (Function.update ω k s) t g = ε := by
    intro s
    rw [← hvt]
    rcases g with g | ⟨y, l⟩
    · rfl
    · have : l ≠ k := by rintro rfl; exact hg y rfl
      simp [val, this]
  simp only [val, Sum.elim_inr] at hvr
  rcases (hω k).1.lt_or_eq with hlo | hlo
  · -- For a shorter duration the wait is longer than the other entry.
    have hs := isSituation_update hω le_rfl (S.lt k).le
    have hε : ε < -N.lower k := by
      have : ((ε : G) : WithTop G) < ((-N.lower k : G) : WithTop G) := by
        rw [← hvr]; exact sup_lt_iff.mpr ⟨hreg, by exact_mod_cast neg_lt_neg hlo⟩
      exact_mod_cast this
    refine h.absurd_of_shorter S hω hs (hoth _) hv (b := ε) ?_ ?_
      (.inr ⟨le_rfl, rfl, by simpa using hlo.le⟩)
    · have h₁ := (h'.low _ hs (src g) (dst N g)).trans net_update_le
      rw [hvg, hsrc, hdst] at h₁
      exact h₁
    · simp only [val, Sum.elim_inr, Function.update_self]
      exact lt_of_lt_of_le (by exact_mod_cast hε) le_sup_right
  · -- For a longer duration the wait is shorter.
    have hε : ε = -N.lower k := by
      have : ((ε : G) : WithTop G) = ((-N.lower k : G) : WithTop G) := by
        rw [← hvr, ← hlo]; exact sup_eq_right.mpr hreg.le
      exact_mod_cast this
    obtain ⟨s, h₁, h₂, h₃⟩ : ∃ s, N.lower k < s ∧ s ≤ N.upper k ∧ r ≤ ((-s : G) : WithTop G) := by
      cases r with
      | top => simp at hreg
      | coe r =>
        have : r < -N.lower k := by exact_mod_cast hreg
        exact ⟨min (N.upper k) (-r), lt_min (S.lt k) (by grind), min_le_left _ _,
          by exact_mod_cast (by have := min_le_right (N.upper k) (-r); grind)⟩
    have hs := isSituation_update hω h₁.le h₂
    subst hsrc
    rw [← hdst] at hv
    refine h'.absurd_of_shorter S hω hs (hoth _) hv (b := -s) ?_ ?_ (.inl ?_)
    · rw [hdst]
      refine (h.low _ hs (src g) (N.act k)).trans ((net_update_le (e := .inr (src g, k))).trans ?_)
      simp only [val, Sum.elim_inr, Function.update_self]
      exact sup_le h₃ le_rfl
    · rw [hvg, hε]; exact_mod_cast neg_lt_neg h₁
    · rw [Function.update_self, ← hlo, abs_of_pos (sub_pos.mpr h₁), hε]; grind

/-- If the entry at `e` is needed although the one at `g` repairs the network, a shortest path from
`src e` to `dst N e` goes through the entry at `g`. -/
private theorem Repairs.cross (h : Repairs N dd c g t) (S : Setting N dd) (hω : N.IsSituation ω)
    (hγ : val ω t g = γ) (dγ : dd ω (src g) (dst N g) = γ) (dε : dd ω (src e) (dst N e) = ε)
    (vε : ¬ Vee ((net N c).projection ω) (src e) (dst N e) ε) :
    ∃ a b : G, dd ω (src e) (src g) ≤ a ∧ dd ω (dst N g) (dst N e) ≤ b ∧ a + γ + b ≤ ε ∧
      (γ < 0 → a ≤ 0) ∧ (0 ≤ γ → 0 ≤ b) := by
  have : (net N (Function.update c g t)).projection ω (src g) (dst N g) = γ :=
    le_antisymm (net_update_le.trans_eq hγ) (dγ.symm.trans_le (h.low ω hω _ _))
  exact ((h.good ω hω _ _ ε dε).cut_le this (S.ref ω hω) (h.low ω hω) (fun x y => net_update_of_ne)
    (h.low_base hω)).resolve_left vε

omit [IsOrderedAddMonoid G] in
private theorem Setting.follows (S : Setting N dd) (h : Repairs N dd c e r)
    (hω : N.IsSituation ω) : Follows N ω (dd ω) :=
  ⟨S.situation_pos hω, fun k => (h.low_base hω _ _).trans ((le_net.mp le_rfl).2 k |>.1 rfl rfl),
    fun k => (h.low_base hω _ _).trans ((le_net.mp le_rfl).2 k |>.2 rfl rfl)⟩

omit [Fintype K] [DecidableEq V] in
/-- The value of the entry at `e` does not depend on the duration of a link whose end moves with
`dst N g` when `e` ends at its start. -/
private theorem Follows.val_update {d : V → V → WithTop G} (h : Follows N ω d) (hd : IsRef d)
    {a b : G} (s : G) (hε : val ω r e = ε)
    (hup : dst N e = N.act k → Relation.ReflTransGen (Up N) (dst N g) (N.tgt k))
    (hb : d (dst N e) (dst N g) ≤ ((-b : G) : WithTop G)) (hsum : ε = a + γ + b)
    (hγ₁ : γ < 0 → a ≤ 0) (hγ₂ : 0 ≤ γ → 0 ≤ b) : val (Function.update ω k s) r e = ε := by
  rcases e with e | ⟨x, l⟩
  · exact hε
  by_cases hl : l = k
  · subst hl
    have h₃ := hd.le_add (h.le_zero hd (hup rfl)) (h.tgt_act l)
    have h₄ := hd.nonneg_add h₃ hb
    have h₅ := h.pos l
    have h₆ : -ω l ≤ ε := by
      have : ((-ω l : G) : WithTop G) ≤ ε := hε ▸ le_sup_right
      exact_mod_cast this
    rcases lt_or_ge γ 0 with h | h
    · have := hγ₁ h; grind
    · have := hγ₂ h; grind
  · rw [← hε]; simp [val, hl]

/-- Two needed entries that are not between the same time-points: the duration of a link that
separates them makes one of the two unnecessary. -/
private theorem Repairs.absurd_of_separated {a b : G} (S : Setting N dd) (h : Repairs N dd c e r)
    (h' : Repairs N dd c g t) (hω : N.IsSituation ω)
    (vε : ¬ Vee ((net N c).projection ω) (src e) (dst N e) ε)
    (vγ : ¬ Vee ((net N c).projection ω) (src g) (dst N g) γ)
    (ha : dd ω (src e) (src g) ≤ a) (hb : dd ω (dst N g) (dst N e) ≤ b)
    (ha' : dd ω (src g) (src e) ≤ ((-a : G) : WithTop G))
    (hb' : dd ω (dst N e) (dst N g) ≤ ((-b : G) : WithTop G)) (hsum : ε = a + γ + b)
    (heε : ∀ s, val (Function.update ω k s) r e = ε)
    (hgγ : ∀ s, val (Function.update ω k s) t g = γ)
    (hk : ∀ (f : V → G) (δ : G), (∀ x, Relation.ReflTransGen (Up N) x (N.tgt k) → f x = δ) →
      (∀ x, ¬ Relation.ReflTransGen (Up N) x (N.tgt k) → f x = 0) →
      f (src g) - f (src e) + (f (dst N e) - f (dst N g)) = δ ∨
        f (src g) - f (src e) + (f (dst N e) - f (dst N g)) = -δ) : False := by
  classical
  obtain ⟨s, hs₁, hs₂, hs₃⟩ : ∃ s, N.lower k ≤ s ∧ s ≤ N.upper k ∧ s ≠ ω k := by
    by_cases h₃ : ω k = N.lower k
    · exact ⟨N.upper k, (S.lt k).le, le_rfl, h₃ ▸ (S.lt k).ne'⟩
    · exact ⟨N.lower k, le_rfl, (S.lt k).le, fun h => h₃ h.symm⟩
  have hω' := isSituation_update hω hs₁ hs₂
  have hoth : ∀ l, l ≠ k → Function.update ω k s l = ω l := fun l hl => by simp [hl]
  have hdω := S.ref ω hω
  have hdω' := S.ref _ hω'
  let f : V → G := fun x => if Relation.ReflTransGen (Up N) x (N.tgt k) then
    Function.update ω k s k - ω k else 0
  have hf := (S.follows h hω).moved hdω S.inj hoth
  obtain ⟨a₁, p₁, p₂, p₃, p₄⟩ := (S.follows h hω).shift (S.follows h hω') hdω hdω' (f := f) hf
    (S.linked ω hω _ _ a ha ha')
  obtain ⟨b₁, q₁, q₂, q₃, q₄⟩ := (S.follows h hω).shift (S.follows h hω') hdω hdω' (f := f) hf
    (S.linked ω hω _ _ b hb hb')
  obtain rfl : a₁ = a := by
    have := hdω.nonneg_add p₁ ha'
    have := hdω.nonneg_add ha p₂
    grind
  obtain rfl : b₁ = b := by
    have := hdω.nonneg_add q₁ hb'
    have := hdω.nonneg_add hb q₂
    grind
  have hδ := hk f (s - ω k) (fun x hx => by simp [f, hx]) fun x hx => by simp [f, hx]
  generalize f (src g) - f (src e) = δ₁ at p₃ p₄ hδ
  generalize f (dst N e) - f (dst N g) = δ₂ at q₃ q₄ hδ
  have hs₀ : s - ω k ≠ 0 := sub_ne_zero.mpr hs₃
  have habs : |Function.update ω k s k - ω k| = |δ₁ + δ₂| := by
    rw [Function.update_self]
    rcases hδ with h | h <;> rw [h]
    rw [abs_neg]
  have hne : δ₁ + δ₂ ≠ 0 := by rcases hδ with h | h <;> grind
  rcases lt_or_gt_of_ne hne with hneg | hpos'
  · refine h.absurd_of_shorter (b := ε + (δ₁ + δ₂)) S hω hω' hoth vε ?_ ?_ (.inl ?_)
    · have := hdω'.le_add (hdω'.le_add p₃
        (((h'.low _ hω' _ _).trans net_update_le).trans_eq (hgγ s))) q₃
      rwa [show a₁ + δ₁ + γ + (b₁ + δ₂) = ε + (δ₁ + δ₂) by grind] at this
    · rw [heε]; exact_mod_cast (by grind : ε + (δ₁ + δ₂) < ε)
    · rw [habs, abs_of_neg hneg]; grind
  · refine h'.absurd_of_shorter (b := γ - (δ₁ + δ₂)) S hω hω' hoth vγ ?_ ?_ (.inl ?_)
    · have := hdω'.le_add (hdω'.le_add p₄
        (((h.low _ hω' _ _).trans net_update_le).trans_eq (heε s))) q₄
      rwa [show -(a₁ + δ₁) + ε + -(b₁ + δ₂) = γ - (δ₁ + δ₂) by grind] at this
    · rw [hgγ]; exact_mod_cast (by grind : γ - (δ₁ + δ₂) < γ)
    · rw [habs, abs_of_pos hpos']; grind

/-- **The exchange step.** If either of two different entries repairs a network, it needs neither.
-/
private theorem Repairs.exchange [Finite V] (S : Setting N dd) (h : Repairs N dd c e r)
    (h' : Repairs N dd c g t) (heg : e ≠ g) (hω : N.IsSituation ω) :
    HasVees ((net N c).projection ω) (dd ω) := by
  by_contra hn
  obtain ⟨ε, hε, dε, vε⟩ := h.needed S hω hn
  obtain ⟨γ, hγ, dγ, vγ⟩ := h'.needed S hω hn
  have hdω := S.ref ω hω
  have fol := S.follows h hω
  obtain ⟨a, b, ha, hb, hab, hγ₁, hγ₂⟩ := h'.cross S hω hγ dγ dε vε
  obtain ⟨a', b', ha', hb', hab', hε₁, hε₂⟩ := h.cross S hω hε dε dγ vγ
  have h₁ := hdω.nonneg_add ha ha'
  have h₂ := hdω.nonneg_add hb hb'
  obtain rfl : a' = -a := by grind
  obtain rfl : b' = -b := by grind
  have hsum : ε = a + γ + b := by grind
  have li := S.linked ω hω _ _ a ha ha'
  have lj := S.linked ω hω _ _ b hb hb'
  have hij : ¬ N.IsLinked (src e) (dst N e) := fun hl => vε <|
    fol.vee hdω (h.low_base hω) (fun k => (le_net.mp le_rfl).2 k |>.1 rfl rfl)
      (fun k => (le_net.mp le_rfl).2 k |>.2 rfl rfl) S.inj hl dε
  by_cases hsame : src e = src g ∧ dst N g = dst N e
  · obtain ⟨h₃, h₄⟩ := hsame
    obtain rfl : γ = ε := by
      rw [← h₃, h₄, dε] at dγ
      exact_mod_cast dγ.symm
    rcases e with ⟨i, j⟩ | ⟨i, k⟩
    · rcases g with ⟨u, v⟩ | ⟨u, k⟩
      · exact heg (by simp only [src, dst, Sum.elim_inl] at h₃ h₄; rw [h₃, h₄])
      · exact h'.absurd_of_parallel S h hω h₃ h₄.symm (by simp) hγ hε vγ
    · refine h.absurd_of_parallel S h' hω h₃.symm h₄ (fun y hy => heg ?_) hε hγ vε
      subst hy
      simp only [src, Sum.elim_inr] at h₃
      rw [h₃]
  obtain ⟨k, hk₁, hk₂, hk⟩ := fol.exists_separating hdω S.inj li lj hij hsame
  exact h.absurd_of_separated S h' hω vε vγ ha hb ha' hb' hsum
    (fun s => fol.val_update hdω (g := g) s hε hk₁ hb' hsum hγ₁ hγ₂)
    (fun s => fol.val_update hdω (g := e) (a := -a) (b := -b) (γ := ε) s hγ hk₂
      (by simpa using hb) (by grind) hε₁ hε₂) hk

end Exchange

end

/-! ### Comparing two networks -/

namespace ExtendedSTNU

variable [Fintype K] [DecidableEq V] {N M : ExtendedSTNU V K G}

/-- All requirements and waits. -/
private def entries (N : ExtendedSTNU V K G) : Slot V K → WithTop G :=
  Sum.elim (fun p => N.req p.1 p.2) fun p => N.wait p.1 p.2

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem IsPart.eq_net (h : M.IsPart N) : M = net N.toSTNU M.entries := by
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := M
  obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
  rfl

private theorem IsEquivalent.eq_net (h : N.IsEquivalent M) : M = net N.toSTNU M.entries := by
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := M
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
  rfl

section Net
variable {N : STNU V K G} {M N' : ExtendedSTNU V K G} {n m c : Slot V K → WithTop G}
  {e : Slot V K} {ω : K → G} {dd : (K → G) → V → V → WithTop G}

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem isPart_net (h : ∀ e, m e = n e ∨ m e = ⊤) : (net N m).IsPart (net N n) :=
  ⟨rfl, rfl, rfl, rfl, fun i j => h (.inl (i, j)), fun x k => h (.inr (x, k))⟩

omit [AddCommGroup G] [LinearOrder G] [Fintype K] in
private theorem isPart_net_update [DecidableEq K] :
    (net N (Function.update n e ⊤)).IsPart (net N n) :=
  isPart_net fun f => by by_cases hf : f = e <;> simp [hf]

omit [AddCommGroup G] [Fintype K] in
private theorem le_update_top [DecidableEq K] (f : Slot V K) :
    n f ≤ Function.update n e ⊤ f := by
  by_cases hf : f = e <;> simp [hf]

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem size_net_le
    (h : ∀ e, (∀ i, e ≠ .inl (i, i)) → n e ≠ ⊤ → m e ≠ ⊤) :
    (net N n).size ≤ (net N m).size :=
  add_le_add
    (Set.encard_le_encard fun p hp => ⟨hp.1, h (.inl p) (by rintro i ⟨⟩; exact hp.1 rfl) hp.2⟩)
    (Set.encard_le_encard fun p hp => h (.inr p) (by simp) hp)

omit [AddCommGroup G] [LinearOrder G] [Fintype K] in
private theorem size_net_erase [DecidableEq K] (he : ∀ i, e ≠ .inl (i, i)) (hn : n e ≠ ⊤) :
    (net N (Function.update n e ⊤)).size + 1 = (net N n).size := by
  rcases e with p | p
  · have h₁ : {q : V × V | q.1 ≠ q.2 ∧ (net N (Function.update n (.inl p) ⊤)).req q.1 q.2 ≠ ⊤} =
        {q | q.1 ≠ q.2 ∧ (net N n).req q.1 q.2 ≠ ⊤} \ {p} := by
      ext q
      by_cases hq : q = p <;> simp [net, hq]
    have h₂ := Set.encard_sdiff_singleton_add_one
      (s := {q : V × V | q.1 ≠ q.2 ∧ (net N n).req q.1 q.2 ≠ ⊤}) (a := p)
      ⟨fun h => he p.1 (congrArg Sum.inl (Prod.ext rfl h.symm)), hn⟩
    simp only [size, h₁]
    rw [← h₂, add_right_comm]
    simp [net]
  · have h₁ : {q : V × K | (net N (Function.update n (.inr p) ⊤)).wait q.1 q.2 ≠ ⊤} =
        {q | (net N n).wait q.1 q.2 ≠ ⊤} \ {p} := by
      ext q
      by_cases hq : q = p <;> simp [net, hq]
    have h₂ := Set.encard_sdiff_singleton_add_one
      (s := {q : V × K | (net N n).wait q.1 q.2 ≠ ⊤}) (a := p) hn
    simp only [size, h₁]
    rw [← h₂, ← add_assoc]
    simp [net]

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem size_ne_top [Finite V] [Finite K] (N : ExtendedSTNU V K G) : N.size ≠ ⊤ :=
  WithTop.add_ne_top.mpr
    ⟨Set.encard_ne_top_iff.mpr (Set.toFinite _), Set.encard_ne_top_iff.mpr (Set.toFinite _)⟩

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem lt_size_of_add_one_eq (h : M.size + 1 = N'.size) (hN : N'.size ≠ ⊤) :
    M.size < N'.size :=
  h ▸ ENat.lt_add_one_iff (fun h' => hN (by rw [← h, h', top_add])) |>.mpr le_rfl

/-- For all durations, `dd` are the shortest distances with the entries `c`, and there are
vee-paths. -/
private def Fits (N : STNU V K G) (c : Slot V K → WithTop G)
    (dd : (K → G) → V → V → WithTop G) : Prop :=
  ∀ ω, N.IsSituation ω → (∀ i j, dd ω i j ≤ (net N c).projection ω i j) ∧
    HasVees ((net N c).projection ω) (dd ω)

private theorem le_net_inf {b : WithTop G} {x y : V} (h₁ : b ≤ (net N n).projection ω x y)
    (h₂ : b ≤ (net N m).projection ω x y) (h : ∀ f, n f ⊓ m f ≤ c f) :
    b ≤ (net N c).projection ω x y := by
  refine le_net.mpr ⟨fun f hf₁ hf₂ => ?_, (le_net.mp h₁).2⟩
  have a₁ := (le_net.mp h₁).1 f hf₁ hf₂
  have a₂ := (le_net.mp h₂).1 f hf₁ hf₂
  rcases f with f | f
  · exact (le_inf a₁ a₂).trans (h _)
  · refine le_trans ?_ (sup_le_sup_right (h (.inr f)) _)
    rw [sup_inf_right]
    exact le_inf a₁ a₂

variable [IsOrderedAddMonoid G]

private theorem isEquivalent_of_fits [Finite V] (hd : ∀ ω, N.IsSituation ω → IsRef (dd ω))
    (hn : Fits N n dd) (hc : Fits N c dd) :
    (net N n).IsEquivalent (net N c) ∧ (net N c).IsDispatchable :=
  ⟨⟨rfl, rfl, rfl, rfl, fun ω hω s => by
    rw [(hc ω hω).2.meets_iff (hc ω hω).1, (hn ω hω).2.meets_iff (hn ω hω).1]⟩,
    fun ω hω => isDispatchable_of_hasVees (hd ω hω) (hc ω hω).1 (hc ω hω).2⟩

/-- Equivalent dispatchable networks have the same shortest distances. -/
private theorem IsEquivalent.exists_fits [Nontrivial G]
    (h : (net N n).IsEquivalent (net N m)) (hn : (net N n).IsDispatchable)
    (hm : (net N m).IsDispatchable) :
    ∃ dd, (∀ ω, N.IsSituation ω → IsRef (dd ω)) ∧ Fits N n dd ∧ Fits N m dd := by
  have ref : ∀ ω, ∃ d, N.IsSituation ω → IsRef d ∧
      ((∀ i j, d i j ≤ (net N n).projection ω i j) ∧ HasVees ((net N n).projection ω) d) ∧
        (∀ i j, d i j ≤ (net N m).projection ω i j) ∧ HasVees ((net N m).projection ω) d := by
    intro ω
    by_cases hω : N.IsSituation ω
    · obtain ⟨d, h₁, h₂, h₃, h₄⟩ := exists_ref (hn ω hω)
      obtain ⟨d', g₁, g₂, g₃, g₄⟩ := exists_ref (hm ω hω)
      have hs := h.schedules ω hω
      have : d = d' := funext₂ fun i j => le_antisymm
        (h₄ d' (fun s hs' => (g₃.meets_iff g₂).mp ((hs s).mpr hs')) i j)
        (g₄ d (fun s hs' => (h₃.meets_iff h₂).mp ((hs s).mp hs')) i j)
      exact ⟨d, fun _ => ⟨h₁, ⟨h₂, h₃⟩, h₄ _ fun s hs' => (hs s).mpr hs', this ▸ g₃⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hω⟩
  choose dd hdd using ref
  exact ⟨dd, fun ω hω => (hdd ω hω).1, fun ω hω => (hdd ω hω).2.1, fun ω hω => (hdd ω hω).2.2⟩

/-- **An entry that an equivalent network does not have can be removed.** Add all entries of the
other network, and remove them one by one with the exchange step. -/
private theorem Fits.erase [Finite V] [DecidableEq K] (hN : Fits N n dd) (hM : Fits N m dd)
    (S : Setting N dd)
    (hn : ∀ x k, n (.inr (x, k)) ≠ ⊤ → n (.inr (x, k)) < ((-N.lower k : G) : WithTop G))
    (hm : ∀ x k, m (.inr (x, k)) ≠ ⊤ → m (.inr (x, k)) < ((-N.lower k : G) : WithTop G))
    (hne : n e ≠ ⊤) (hme : m e = ⊤) : Fits N (Function.update n e ⊤) dd := by
  have := Fintype.ofFinite V
  let c : Finset (Slot V K) → Slot V K → WithTop G := fun S f =>
    Function.update n e ⊤ f ⊓ if f ∈ S then m f else ⊤
  have hcn : ∀ S, ∀ f, f ≠ e → c S f ≤ n f := fun S f hf =>
    inf_le_left.trans_eq (Function.update_of_ne hf _ _)
  have hinf : ∀ S f, n f ⊓ m f ≤ c S f := by
    intro S f
    refine le_inf (inf_le_left.trans ?_) (inf_le_right.trans ?_)
    · exact le_update_top f
    · split_ifs <;> simp
  have low : ∀ {c : Slot V K → WithTop G}, (∀ f, n f ⊓ m f ≤ c f) → ∀ ω, N.IsSituation ω →
      ∀ i j, dd ω i j ≤ (net N c).projection ω i j := fun h ω hω i j =>
    le_net_inf ((hN ω hω).1 i j) ((hM ω hω).1 i j) h
  have step : ∀ T : Finset (Slot V K),
      (∀ ω, N.IsSituation ω → HasVees ((net N (c T)).projection ω) (dd ω)) →
      ∀ ω, N.IsSituation ω → HasVees ((net N (c ∅)).projection ω) (dd ω) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact id
    | insert g T hg ih =>
      intro hG
      refine ih ?_
      have hins : c (insert g T) = Function.update (c T) g (c T g ⊓ m g) := by
        funext f
        by_cases hf : f = g <;> simp [c, hf, hg]
      rcases le_or_gt (c T g) (m g) with hle | hlt
      · rw [inf_eq_left.mpr hle, Function.update_eq_self] at hins
        exact hins ▸ hG
      rw [inf_eq_right.mpr hlt.le] at hins
      have heg : e ≠ g := by
        rintro rfl
        exact absurd hlt (by simp [hme])
      have hle : ∀ f, n f ⊓ m f ≤ Function.update (c T) e (n e) f := fun f => by
        by_cases hf : f = e <;> simp [hf, hinf T f]
      have r₁ : Repairs N dd (c T) e (n e) :=
        ⟨by simp [c, hme], low hle, fun ω hω => (hN ω hω).2.mono (S.ref ω hω)
          (fun i j => net_mono fun f => by
            by_cases hf : f = e <;> simp [hf, hcn T f]) (low hle ω hω),
          by
            rintro x k rfl
            exact hn x k hne⟩
      have r₂ : Repairs N dd (c T) g (m g) :=
        ⟨hlt.le, hins ▸ low (hinf _), hins ▸ hG,
          by
            rintro x k rfl
            exact hm x k (hlt.trans_le le_top).ne⟩
      exact fun ω hω => r₁.exchange S r₂ heg hω
  have hc : c ∅ = Function.update n e ⊤ := funext fun f => by simp [c]
  rw [← hc]
  refine fun ω hω => ⟨low (hinf ∅) ω hω, step Finset.univ (fun ω hω => ?_) ω hω⟩
  exact (hM ω hω).2.mono (S.ref ω hω) (fun i j => net_mono fun f => by simp [c])
    (low (hinf _) ω hω)

end Net

/-! ### Waits that never end early -/

/-- All waits are longer than the least durations of their links. -/
private def IsRegular (N : ExtendedSTNU V K G) : Prop :=
  ∀ x k, N.wait x k ≠ ⊤ → N.wait x k < ((-N.lower k : G) : WithTop G)

section
variable [IsOrderedAddMonoid G]

/-- Every wait that is over when its link can end is a requirement. -/
private noncomputable def regularize (N : ExtendedSTNU V K G) : ExtendedSTNU V K G :=
  open Classical in
  { N with
    req := fun i j => N.req i j ⊓ Finset.univ.inf fun k =>
      if N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k then N.wait i k else ⊤
    wait := fun x k => if ((-N.lower k : G) : WithTop G) ≤ N.wait x k then ⊤ else N.wait x k }

omit [IsOrderedAddMonoid G] in
private theorem isRegular_regularize (N : ExtendedSTNU V K G) : N.regularize.IsRegular := by
  classical
  intro x k h
  simp only [regularize] at h ⊢
  split_ifs at h ⊢ with h'
  · exact absurd rfl h
  · exact not_le.mp h'

private theorem projection_regularize {ω : K → G} (hω : N.IsSituation ω) :
    N.regularize.projection ω = N.projection ω := by
  classical
  funext i j
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_projection_iff, le_projection_iff]
  have hneg : ∀ k, ((-ω k : G) : WithTop G) ≤ ((-N.lower k : G) : WithTop G) := fun k => by
    exact_mod_cast neg_le_neg (hω k).1
  simp only [regularize, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, fun k => ⟨(h₃ k).1, fun hk => ⟨((h₃ k).2 hk).1, ?_⟩⟩⟩
    by_cases hw : ((-N.lower k : G) : WithTop G) ≤ N.wait i k
    · have := h₂ k
      simp only [hk, hw, and_self, ↓reduceIte] at this
      exact this.trans le_sup_left
    · have := ((h₃ k).2 hk).2
      simpa only [hw, ↓reduceIte] using this
  · rintro ⟨h₁, h₃⟩
    refine ⟨⟨h₁, fun k => ?_⟩, fun k => ⟨(h₃ k).1, fun hk => ⟨((h₃ k).2 hk).1, ?_⟩⟩⟩
    · split_ifs with h
      · exact ((h₃ k).2 h.1).2.trans (sup_le le_rfl ((hneg k).trans h.2))
      · exact le_top
    · split_ifs with h
      · simp
      · exact ((h₃ k).2 hk).2

omit [IsOrderedAddMonoid G] in
private theorem size_regularize_le (N : ExtendedSTNU V K G) :
    N.regularize.size ≤ N.size := by
  classical
  have key : ∀ p : V × V, p.1 ≠ p.2 ∧ N.regularize.req p.1 p.2 ≠ ⊤ → N.req p.1 p.2 = ⊤ →
      ∃ k, N.act k = p.2 ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait p.1 k ∧ N.wait p.1 k ≠ ⊤ := by
    rintro ⟨i, j⟩ ⟨-, h⟩ h₀
    by_contra! hno
    refine h ?_
    simp only [regularize]
    rw [show N.req i j = ⊤ from h₀, top_inf_eq, Finset.inf_eq_top_iff]
    intro k _
    split_ifs with hk
    · exact hno k hk.1 hk.2
    · rfl
  let A : Set (V × V) := {p | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤}
  let W : Set (V × K) := {p | N.regularize.wait p.1 p.2 ≠ ⊤}
  let W' : Set (V × K) := {p | N.wait p.1 p.2 ≠ ⊤ ∧ N.regularize.wait p.1 p.2 = ⊤}
  have h₁ : {p : V × V | p.1 ≠ p.2 ∧ N.regularize.req p.1 p.2 ≠ ⊤} ⊆
      A ∪ (fun p : V × K => (p.1, N.act p.2)) '' W' := by
    rintro ⟨i, j⟩ hp
    by_cases h : N.req i j = ⊤
    · obtain ⟨k, rfl, h₂, h₃⟩ := key _ hp h
      exact .inr ⟨(i, k), ⟨h₃, by simp only [regularize]; exact ite_eq_left h₂⟩, rfl⟩
    · exact .inl ⟨hp.1, h⟩
  have h₂ : W' ∪ W ⊆ {p : V × K | N.wait p.1 p.2 ≠ ⊤} := by
    rintro p (hp | hp)
    · exact hp.1
    · intro h
      exact hp (by simp only [regularize]; split_ifs; exacts [rfl, h])
  have h₃ : Disjoint W' W := Set.disjoint_left.mpr fun p hp hp' => hp' hp.2
  have h₄ := (Set.encard_le_encard h₁).trans (Set.encard_union_le _ _)
  have h₅ := Set.encard_image_le (fun p : V × K => (p.1, N.act p.2)) W'
  have h₆ := Set.encard_le_encard h₂
  rw [Set.encard_union_eq h₃] at h₆
  exact (add_le_add_left (h₄.trans (add_le_add_right h₅ _)) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add_right h₆ _))

end

/-- Every requirement of `N.regularize` comes from an entry of `N`. -/
private theorem exists_slot (N : ExtendedSTNU V K G) (i j : V) : ∃ e : Slot V K, src e = i ∧
    dst N.toSTNU e = j ∧ N.entries e = N.regularize.req i j ∧
      ∀ x k, e = .inr (x, k) → ((-N.lower k : G) : WithTop G) ≤ N.wait x k := by
  classical
  let f : K → WithTop G := fun k =>
    if N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k then N.wait i k else ⊤
  change ∃ e : Slot V K, _ ∧ _ ∧ _ = N.req i j ⊓ Finset.univ.inf f ∧ _
  rcases le_or_gt (N.req i j) (Finset.univ.inf f) with h | h
  · exact ⟨.inl (i, j), rfl, rfl, (inf_eq_left.mpr h).symm, by simp⟩
  · have hK : (Finset.univ : Finset K).Nonempty := by
      by_contra hK
      simp [Finset.not_nonempty_iff_eq_empty.mp hK] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf _ hK f
    by_cases hc : N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k
    · refine ⟨.inr (i, k), rfl, hc.1, ?_, ?_⟩
      · rw [inf_eq_right.mpr h.le, hk]
        exact (ite_eq_left hc).symm
      · rintro x l ⟨⟩; exact hc.2
    · rw [hk, show f k = ⊤ from ite_eq_right hc] at h
      exact absurd h not_top_lt

/-- An entry of `N` that a requirement of `N.regularize` comes from. -/
private noncomputable def slotOf (N : ExtendedSTNU V K G) (i j : V) : Slot V K :=
  (N.exists_slot i j).choose

/-- The entries of `N` that the entries `p` of a part of `N.regularize` come from. -/
private def Kept (N : ExtendedSTNU V K G) (p : Slot V K → WithTop G) (e : Slot V K) : Prop :=
  (∃ i j, p (.inl (i, j)) ≠ ⊤ ∧ N.slotOf i j = e) ∨ ∃ x k, p (.inr (x, k)) ≠ ⊤ ∧ .inr (x, k) = e

open Classical in
/-- The part of `N` that corresponds to the entries `p` of a part of `N.regularize`. -/
private noncomputable def pulled (N : ExtendedSTNU V K G) (p : Slot V K → WithTop G)
    (e : Slot V K) : WithTop G := if N.Kept p e then N.entries e else ⊤

section Pulled
variable {p : Slot V K → WithTop G}

private theorem kept_of_pulled {e : Slot V K} (h : N.pulled p e ≠ ⊤) : N.Kept p e := by
  by_contra h'
  exact h (ite_eq_right h')

private theorem entries_of_part (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤) :
    (∀ i j, p (.inl (i, j)) ≠ ⊤ → N.entries (N.slotOf i j) = p (.inl (i, j))) ∧
      ∀ x k, p (.inr (x, k)) ≠ ⊤ → N.entries (.inr (x, k)) = p (.inr (x, k)) := by
  classical
  refine ⟨fun i j h => (N.exists_slot i j).choose_spec.2.2.1.trans ((hp _).resolve_right h).symm,
    fun x k h => ?_⟩
  have h₁ := (hp _).resolve_right h
  rw [h₁] at h ⊢
  simp only [entries, regularize, Sum.elim_inr] at h ⊢
  split_ifs at h ⊢
  · exact absurd rfl h
  · rfl

private theorem projection_pulled [IsOrderedAddMonoid G]
    (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤) {ω : K → G} (hω : N.IsSituation ω) :
    (net N.toSTNU (N.pulled p)).projection ω = (net N.toSTNU p).projection ω := by
  classical
  obtain ⟨hr, hw⟩ := entries_of_part hp
  have vt : ∀ e : Slot V K, val ω ⊤ e = ⊤ := fun e => by rcases e <;> simp [val]
  have hv : ∀ i j, p (.inl (i, j)) ≠ ⊤ →
      val ω (N.pulled p (N.slotOf i j)) (N.slotOf i j) = p (.inl (i, j)) := by
    intro i j h
    obtain ⟨-, -, -, h₄⟩ := (N.exists_slot i j).choose_spec
    rw [show N.pulled p (N.slotOf i j) = _ from ite_eq_left (.inl ⟨i, j, h, rfl⟩), hr i j h]
    rcases hs : N.slotOf i j with q | ⟨x, k⟩
    · rfl
    · refine sup_eq_left.mpr ?_
      rw [← hr i j h, hs]
      exact le_trans (by exact_mod_cast neg_le_neg (hω k).1) (h₄ x k hs)
  have hv' : ∀ x k, p (.inr (x, k)) ≠ ⊤ → N.pulled p (.inr (x, k)) = p (.inr (x, k)) :=
    fun x k h => (ite_eq_left (.inr ⟨x, k, h, rfl⟩)).trans (hw x k h)
  funext x y
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_net, le_net]
  refine and_congr_left fun _ => ⟨fun h e h₁ h₂ => ?_, fun h e h₁ h₂ => ?_⟩
  · by_cases he : p e = ⊤
    · rw [he, vt]; exact le_top
    rcases e with ⟨i, j⟩ | ⟨x, k⟩
    · obtain rfl : i = _ := h₁
      obtain rfl : j = _ := h₂
      obtain ⟨h₁, h₂, -⟩ := (N.exists_slot i j).choose_spec
      exact (h (N.slotOf i j) h₁ h₂).trans_eq (hv i j he)
    · have := h (.inr (x, k)) h₁ h₂
      rwa [hv' x k he] at this
  · by_cases he : N.pulled p e = ⊤
    · rw [he, vt]; exact le_top
    rcases kept_of_pulled he with ⟨i, j, h₃, rfl⟩ | ⟨x, k, h₃, rfl⟩
    · obtain ⟨h₄, h₅, -⟩ := (N.exists_slot i j).choose_spec
      rw [hv i j h₃]
      exact h (.inl (i, j)) (h₄.symm.trans h₁) (h₅.symm.trans h₂)
    · rw [hv' x k h₃]
      exact h _ h₁ h₂

private theorem size_pulled_le (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤)
    (hdiag : ∀ k, ((-N.lower k : G) : WithTop G) ≤ N.wait (N.act k) k →
      N.wait (N.act k) k = ⊤) : (net N.toSTNU (N.pulled p)).size ≤ (net N.toSTNU p).size := by
  classical
  let A : Set (V × V) := {q | q.1 ≠ q.2 ∧ N.pulled p (.inl q) ≠ ⊤}
  let W : Set (V × K) :=
    {q | N.slotOf q.1 (N.act q.2) = .inr q ∧ p (.inl (q.1, N.act q.2)) ≠ ⊤}
  let f : V × K → V × V := fun q => (q.1, N.act q.2)
  have slot : ∀ {i j e}, N.slotOf i j = e → src e = i ∧ dst N.toSTNU e = j := by
    rintro i j _ rfl
    exact ⟨(N.exists_slot i j).choose_spec.1, (N.exists_slot i j).choose_spec.2.1⟩
  have hf : Set.InjOn f W := by
    rintro ⟨x, k⟩ ⟨h₁, -⟩ ⟨x', k'⟩ ⟨h₂, -⟩ h
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h
    simp only at h₁ h₂ h₃ h₄
    subst h₃
    rw [h₄, h₂] at h₁
    exact (Sum.inr.inj h₁).symm
  have hA : ∀ q ∈ A, N.slotOf q.1 q.2 = .inl q ∧ p (.inl q) ≠ ⊤ := by
    rintro q ⟨-, hq⟩
    rcases kept_of_pulled hq with ⟨i, j, h₃, h₄⟩ | ⟨x, k, -, h₄⟩
    · obtain rfl : q = (i, j) := Prod.ext (slot h₄).1 (slot h₄).2
      exact ⟨h₄, h₃⟩
    · simp at h₄
  have hdis : Disjoint A (f '' W) := by
    rw [Set.disjoint_left]
    rintro _ hq ⟨q, ⟨h₁, -⟩, rfl⟩
    have := (hA _ hq).1
    simp [f, h₁] at this
  have h₁ : A ∪ f '' W ⊆ {q | q.1 ≠ q.2 ∧ p (.inl q) ≠ ⊤} := by
    rintro _ (hq | ⟨⟨x, k⟩, ⟨h₁, h₂⟩, rfl⟩)
    · exact ⟨hq.1, (hA _ hq).2⟩
    · refine ⟨fun h : x = N.act k => h₂ ?_, h₂⟩
      have h₃ := (entries_of_part hp).1 _ _ h₂
      have h₄ := (N.exists_slot x (N.act k)).choose_spec.2.2.2 _ _ h₁
      simp only at h₁ h₃ h₄ ⊢
      rw [← h₃, h₁]
      subst h
      exact hdiag k h₄
  have h₂ : {q : V × K | N.pulled p (.inr q) ≠ ⊤} ⊆ W ∪ {q | p (.inr q) ≠ ⊤} := by
    rintro q hq
    rcases kept_of_pulled hq with ⟨i, j, h₃, h₄⟩ | ⟨x, k, h₃, h₄⟩
    · obtain ⟨rfl, rfl⟩ := slot h₄
      exact .inl ⟨h₄, h₃⟩
    · obtain rfl := Sum.inr.inj h₄; exact .inr h₃
  have h₃ := Set.encard_le_encard h₁
  rw [Set.encard_union_eq hdis, hf.encard_image] at h₃
  have h₄ := (Set.encard_le_encard h₂).trans (Set.encard_union_le _ _)
  exact (add_le_add_right h₄ _).trans ((add_assoc _ _ _).symm.trans_le (add_le_add_left h₃ _))

end Pulled

/-! ### Main results -/

variable [IsOrderedAddMonoid G]

/-- An irredundant network has no wait of the start of a link for the end of that link. -/
private theorem IsIrredundant.wait_act [Finite V] [Nontrivial G] (h : N.IsIrredundant)
    (k : K) : N.wait (N.act k) k = ⊤ := by
  classical
  by_contra hw
  let e : Slot V K := .inr (N.act k, k)
  have hself : N.IsEquivalent N := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨dd, hd, hn, -⟩ := IsEquivalent.exists_fits (N := N.toSTNU) (n := N.entries)
    (m := N.entries) hself h.1 h.1
  have hle := le_update_top (n := N.entries) (e := e)
  obtain ⟨g₁, g₂⟩ := isEquivalent_of_fits hd hn (c := Function.update N.entries e ⊤) fun ω hω => by
    have low := fun i j => ((hn ω hω).1 i j).trans (net_mono (N := N.toSTNU) (ω := ω) hle)
    refine ⟨low, ?_⟩
    have h₀ := (hn ω hω).1 (N.act k) (N.act k)
    cases hc : (net N.toSTNU N.entries).projection ω (N.act k) (N.act k) with
    | top =>
      have : (net N.toSTNU (Function.update N.entries e ⊤)).projection ω =
          (net N.toSTNU N.entries).projection ω := by
        funext x y
        by_cases hxy : x = src e ∧ y = dst N.toSTNU e
        · obtain ⟨rfl, rfl⟩ := hxy
          have h₃ := net_mono (N := N.toSTNU) (ω := ω) (x := N.act k) (y := N.act k) hle
          rw [hc, top_le_iff] at h₃
          exact h₃.trans hc.symm
        · exact (net_update_of_ne hxy).symm
      rw [this]; exact (hn ω hω).2
    | coe c =>
      rw [hc, (hd ω hω).self] at h₀
      have h₀ : 0 ≤ c := by exact_mod_cast h₀
      exact (hn ω hω).2.of_vee hc (hd ω hω) (hn ω hω).1
        (fun x y hxy => (net_update_of_ne (e := e) hxy).symm) low ((Vee.nil _).mono_right h₀)
  have h₁ := h.2 _ (isPart_net_update (n := N.entries)) g₁ g₂
  exact h₁.not_gt (lt_size_of_add_one_eq
    (size_net_erase (N := N.toSTNU) (n := N.entries) (e := e) (by simp [e]) hw) (size_ne_top N))

private theorem isEquivalent_regularize (N : ExtendedSTNU V K G) :
    N.IsEquivalent N.regularize :=
  ⟨rfl, rfl, rfl, rfl, fun ω hω s => by rw [projection_regularize hω]⟩

private theorem IsDispatchable.regularize (h : N.IsDispatchable) : N.regularize.IsDispatchable :=
  fun ω hω => by rw [projection_regularize (N := N) hω]; exact h ω hω

omit [IsOrderedAddMonoid G] in
private theorem IsEquivalent.trans {P : ExtendedSTNU V K G} (h : N.IsEquivalent M)
    (h' : M.IsEquivalent P) : N.IsEquivalent P :=
  ⟨h'.act.trans h.act, h'.tgt.trans h.tgt, h'.lower.trans h.lower, h'.upper.trans h.upper,
    fun ω hω s => (h'.schedules ω (fun k => by rw [h.lower, h.upper]; exact hω k) s).trans
      (h.schedules ω hω s)⟩

/-- Parts of `N.regularize` are not smaller than an irredundant `N` either. -/
private theorem IsIrredundant.size_le_of_isPart_regularize [Finite V] [Nontrivial G]
    (h : N.IsIrredundant) {P : ExtendedSTNU V K G}
    (hP : P.IsPart N.regularize) (he : N.IsEquivalent P) (hD : P.IsDispatchable) :
    N.size ≤ P.size := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, P = net N.toSTNU p := ⟨_, hP.eq_net⟩
  have hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤ := by
    rintro (⟨i, j⟩ | ⟨x, k⟩)
    · exact hP.req i j
    · exact hP.wait x k
  refine (h.2 (net N.toSTNU (N.pulled p)) (isPart_net (n := N.entries) fun e => ?_)
    ⟨rfl, rfl, rfl, rfl, fun ω hω s => ?_⟩ fun ω hω => ?_).trans
      (size_pulled_le hp fun k _ => h.wait_act k)
  · by_cases hk : N.Kept p e
    · exact .inl (ite_eq_left hk)
    · exact .inr (ite_eq_right hk)
  · rw [projection_pulled hp hω]; exact he.schedules ω hω s
  · rw [projection_pulled hp hω]; exact hD ω hω

/-- `IsIrredundant.size_le` if there is more than one time. -/
private theorem IsIrredundant.size_le_of_nontrivial [Finite V] [Nontrivial G]
    (h : N.IsIrredundant) (hN : N.toSTNU.WellFormed) (hlt : ∀ k, N.lower k < N.upper k)
    (hfix : N.OnlyLinksFix) (he : N.IsEquivalent M) (hM : M.IsDispatchable) :
    N.size ≤ M.size := by
  classical
  have hNR := h.size_le_of_isPart_regularize (P := N.regularize)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩ (isEquivalent_regularize N)
    h.1.regularize
  refine hNR.trans (le_trans ?_ (size_regularize_le M))
  have he' := he.trans (isEquivalent_regularize M)
  have hm := isRegular_regularize M
  have hMd := hM.regularize
  obtain ⟨m, hm'⟩ : ∃ m, M.regularize = net N.toSTNU m := ⟨_, he'.eq_net⟩
  rw [hm'] at he' hm hMd ⊢
  have hNM : (net N.toSTNU N.regularize.entries).IsEquivalent (net N.toSTNU m) :=
    ⟨rfl, rfl, rfl, rfl, fun ω hω s => (he'.schedules ω hω s).trans
      ((isEquivalent_regularize N).schedules ω hω s).symm⟩
  obtain ⟨dd, hd, hn₁, hm₁⟩ := hNM.exists_fits h.1.regularize hMd
  have S : Setting N.toSTNU dd := ⟨hN.lower_pos, hlt, hN.tgt_injective, hd, by
    intro ω hω i j a h₁ h₂
    by_contra hl
    obtain ⟨s, hs, hne⟩ := hfix ω hω i j hl a
    rw [← projection_regularize hω] at hs
    have hs := ((hn₁ ω hω).2.meets_iff (hn₁ ω hω).1).mp hs
    have a₁ := (hs i j).trans (add_le_add_right h₁ _)
    have a₂ := (hs j i).trans (add_le_add_right h₂ _)
    have a₁ : s j ≤ s i + a := by exact_mod_cast a₁
    have a₂ : s i ≤ s j + -a := by exact_mod_cast a₂
    exact hne (by grind)⟩
  refine size_net_le (n := N.regularize.entries) fun e hdiag hne hme => ?_
  obtain ⟨g₁, g₂⟩ := isEquivalent_of_fits hd hn₁
    (hn₁.erase hm₁ S (isRegular_regularize N) hm hne hme)
  have := (size_regularize_le N).trans (h.size_le_of_isPart_regularize
    (isPart_net_update (n := N.regularize.entries))
    ((isEquivalent_regularize N).trans g₁) g₂)
  exact this.not_gt (lt_size_of_add_one_eq
    (size_net_erase (N := N.toSTNU) hdiag hne) (size_ne_top N.regularize))

/-- **An irredundant network has the fewest entries.** Let the least durations be positive, and
let different links have different ends. If each link can take different durations, and only links
put time-points at a fixed distance, then a dispatchable network from which no requirement or wait
can be removed is as small as every equivalent dispatchable network. -/
public theorem IsIrredundant.size_le (h : N.IsIrredundant) (hN : N.toSTNU.WellFormed)
    (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix) (he : N.IsEquivalent M)
    (hM : M.IsDispatchable) : N.size ≤ M.size := by
  have := finite_of_isDispatchable (h.1 N.lower fun k => ⟨le_rfl, hN.lower_le_upper k⟩)
  rcases subsingleton_or_nontrivial G with hG | hG
  · have hK : IsEmpty K := ⟨fun k => (hlt k).ne (Subsingleton.elim _ _)⟩
    have hl : ∀ i j, N.IsLinked i j → i = j := fun i j h => by
      induction h with
      | rel _ _ h => exact hK.elim h.choose
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hV : Subsingleton V := ⟨fun i j => by_contra fun hij => by
      obtain ⟨s, -, hs⟩ := hfix N.lower hK.elim i j (fun h => hij (hl i j h)) 0
      exact hs (Subsingleton.elim _ _)⟩
    refine le_of_eq_of_le ?_ zero_le
    have h₁ : {p : V × V | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤} = ∅ := by
      ext p
      simp [Subsingleton.elim p.1 p.2]
    have h₂ : {p : V × K | N.wait p.1 p.2 ≠ ⊤} = ∅ := by
      ext p
      exact hK.elim p.2
    simp only [size, h₁, h₂, Set.encard_empty, add_zero]
  · exact h.size_le_of_nontrivial hN hlt hfix he hM

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
/-- One entry of a network can be removed, unless it has none. -/
private theorem exists_isPart_size_add_one (h : N.size ≠ 0) :
    ∃ M : ExtendedSTNU V K G, M.IsPart N ∧ M.size + 1 = N.size := by
  classical
  suffices ∃ e : Slot V K, (net N.toSTNU (Function.update N.entries e ⊤)).size + 1 = N.size by
    obtain ⟨e, he⟩ := this
    exact ⟨_, isPart_net_update (n := N.entries), he⟩
  by_cases h₁ : {p : V × V | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤} = ∅
  · obtain ⟨p, hp⟩ : {p : V × K | N.wait p.1 p.2 ≠ ⊤}.Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h₂ => h (by simp only [size, h₁, h₂]; simp)
    exact ⟨.inr p, size_net_erase (n := N.entries) (by simp) hp⟩
  · obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp h₁
    exact ⟨.inl p, size_net_erase (n := N.entries) (by rintro i ⟨⟩; exact hp.1 rfl) hp.2⟩

omit [DecidableEq V] in
/-- If all times are the same, every network is dispatchable. -/
private theorem isDispatchable_of_subsingleton [Finite V] [Subsingleton G]
    (D : V → V → WithTop G) : TemporalNetworks.IsDispatchable D := by
  have h₀ : ∀ i j, ¬ D i j < 0 := fun i j => not_lt.mpr <| by
    cases D i j with
    | top => exact le_top
    | coe a => exact_mod_cast (Subsingleton.elim 0 a).le
  exact isDispatchable_iff_hasVeePaths.mpr <| hasVeePaths_of_merge (rank := fun _ => 0)
    (fun u v h => absurd h (h₀ u v))
    fun _ v x _ e _ he _ h => absurd (he ▸ (by exact_mod_cast h) : D v x < 0) (h₀ v x)

/-- `IsDispatchable.isIrredundant_iff` in the direction that has content, if there is more than one
time. -/
private theorem IsDispatchable.size_le_of_isPart [Finite V] [Nontrivial G]
    (h : N.IsDispatchable) (hN : ∀ M : ExtendedSTNU V K G, M.IsPart N → N.IsEquivalent M →
      M.IsDispatchable → M.size + 1 ≠ N.size) (h₁ : M.IsPart N) (h₂ : N.IsEquivalent M)
    (h₃ : M.IsDispatchable) : N.size ≤ M.size := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, M = net N.toSTNU m := ⟨_, h₁.eq_net⟩
  refine size_net_le (n := N.entries) fun e hdiag hne hme => ?_
  obtain ⟨dd, hd, hn, hm⟩ := IsEquivalent.exists_fits (n := N.entries) h₂ h h₃
  have hle : ∀ f, N.entries f ≤ Function.update N.entries e ⊤ f ∧
      Function.update N.entries e ⊤ f ≤ m f := by
    intro f
    by_cases hf : f = e
    · subst hf; simp [hme]
    · rw [Function.update_of_ne hf]
      refine ⟨le_rfl, ?_⟩
      have : m f = N.entries f ∨ m f = ⊤ := by
        rcases f with ⟨i, j⟩ | ⟨x, k⟩
        · exact h₁.req i j
        · exact h₁.wait x k
      rcases this with h | h <;> simp [h]
  have low : ∀ ω, N.IsSituation ω → ∀ i j, dd ω i j ≤
      (net N.toSTNU (Function.update N.entries e ⊤)).projection ω i j := fun ω hω i j =>
    ((hn ω hω).1 i j).trans (net_mono fun f => (hle f).1)
  obtain ⟨g₁, g₂⟩ := isEquivalent_of_fits hd hn (c := Function.update N.entries e ⊤) fun ω hω =>
    ⟨low ω hω, (hm ω hω).2.mono (hd ω hω) (fun i j => net_mono fun f => (hle f).2) (low ω hω)⟩
  exact hN _ (isPart_net_update (n := N.entries)) g₁ g₂ (size_net_erase hdiag hne)

omit [IsOrderedAddMonoid G] in
/-- An irredundant network has finitely many entries. -/
private theorem IsIrredundant.size_ne_top (h : N.IsIrredundant) : N.size ≠ ⊤ := by
  by_cases hω : ∃ ω, N.IsSituation ω
  · obtain ⟨ω, hω⟩ := hω
    have := finite_of_isDispatchable (h.1 ω hω)
    exact ExtendedSTNU.size_ne_top N
  · -- Without durations, the network without entries is equivalent and dispatchable.
    have h₁ := h.2 (net N.toSTNU fun _ => ⊤) (isPart_net (n := N.entries) fun _ => .inr rfl)
      ⟨rfl, rfl, rfl, rfl, fun ω h => absurd ⟨ω, h⟩ hω⟩ fun ω h => absurd ⟨ω, h⟩ hω
    have h₂ : (net N.toSTNU fun _ => ⊤).size = 0 := by simp [size, net]
    exact ne_top_of_le_ne_top (by simp [h₂]) h₁

/-- **It is enough to look at one entry at a time.** A dispatchable network is irredundant if no
part of it with one entry less is both equivalent and dispatchable. -/
public theorem IsDispatchable.isIrredundant_iff (h : N.IsDispatchable) :
    N.IsIrredundant ↔ ∀ M : ExtendedSTNU V K G, M.IsPart N → N.IsEquivalent M →
      M.IsDispatchable → M.size + 1 ≠ N.size := by
  refine ⟨fun hN M h₁ h₂ h₃ h₄ => (hN.2 M h₁ h₂ h₃).not_gt
    (lt_size_of_add_one_eq h₄ hN.size_ne_top), fun hN => ⟨h, ?_⟩⟩
  intro M h₁ h₂ h₃
  -- Without durations, or with only one time, every part is equivalent and dispatchable.
  have all : (∀ P : ExtendedSTNU V K G, P.IsPart N → N.IsEquivalent P ∧ P.IsDispatchable) →
      N.size ≤ M.size := by
    intro hall
    by_contra hlt
    obtain ⟨P, hP, hs⟩ := exists_isPart_size_add_one (N := N) (ne_zero_of_lt (not_le.mp hlt))
    exact hN P hP (hall P hP).1 (hall P hP).2 hs
  by_cases hω : ∃ ω, N.IsSituation ω
  · obtain ⟨ω, hω⟩ := hω
    have := finite_of_isDispatchable (h ω hω)
    rcases subsingleton_or_nontrivial G with hG | hG
    · refine all fun P hP => ⟨⟨hP.act, hP.tgt, hP.lower, hP.upper, fun ω _ s => ?_⟩,
        fun ω _ => isDispatchable_of_subsingleton _⟩
      have hle : ∀ (a b : G) (x : WithTop G), (a : WithTop G) ≤ b + x := fun a b x => by
        cases x with
        | top => simp
        | coe c => exact_mod_cast (Subsingleton.elim a (b + c)).le
      exact iff_of_true (fun _ _ => hle _ _ _) fun _ _ => hle _ _ _
    · exact h.size_le_of_isPart hN h₁ h₂ h₃
  · refine all fun P hP => ⟨⟨hP.act, hP.tgt, hP.lower, hP.upper, fun ω h => absurd ⟨ω, h⟩ hω⟩,
      fun ω h => absurd ⟨ω, fun k => ?_⟩ hω⟩
    rw [← hP.lower, ← hP.upper]
    exact h k

omit [IsOrderedAddMonoid G] in
/-- Every dispatchable network has an irredundant part that is equivalent. -/
public theorem IsDispatchable.exists_isPart_isIrredundant (h : N.IsDispatchable) :
    ∃ M : ExtendedSTNU V K G, M.IsPart N ∧ N.IsEquivalent M ∧ M.IsIrredundant := by
  obtain ⟨M, ⟨h₁, h₂, h₃⟩, hmin⟩ :=
    (InvImage.wf (size (V := V) (K := K) (G := G)) wellFounded_lt).has_min
    {M | M.IsPart N ∧ N.IsEquivalent M ∧ M.IsDispatchable}
    ⟨N, ⟨rfl, rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩, h⟩
  refine ⟨M, h₁, h₂, h₃, fun P p₁ p₂ p₃ => not_lt.mp (hmin P ⟨⟨p₁.act.trans h₁.act,
    p₁.tgt.trans h₁.tgt, p₁.lower.trans h₁.lower, p₁.upper.trans h₁.upper, fun i j => ?_,
    fun x k => ?_⟩, h₂.trans p₂, p₃⟩)⟩
  · exact (p₁.req i j).elim (fun h => h ▸ h₁.req i j) .inr
  · exact (p₁.wait x k).elim (fun h => h ▸ h₁.wait x k) .inr

/-! ### Examples -/

/-- The activation `2` and the end `3` of a link of duration between `1` and `5`. The time-points
`0` and `1` wait for the end, for up to `2` and `3` after the activation. -/
private def waiting (r : Fin 4 → Fin 4 → WithTop ℤ) : ExtendedSTNU (Fin 4) (Fin 1) ℤ where
  act _ := 2
  tgt _ := 3
  lower _ := 1
  upper _ := 5
  req := r
  wait x _ := ![((-2 : ℤ) : WithTop ℤ), ((-3 : ℤ) : WithTop ℤ), ⊤, ⊤] x

/-- Deadlines for `0` and `1`, from both ends of the link. -/
private def deadlines : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![(2 : ℤ), (11 : ℤ), ⊤, ⊤], ![0, (9 : ℤ), ⊤, ⊤]]

/-- One deadline for `1`, from `0`, in place of two. -/
private def oneDeadline : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, (9 : ℤ), ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![(2 : ℤ), ⊤, ⊤, ⊤], ![0, ⊤, ⊤, ⊤]]

/-- No deadline for `1`. -/
private def noDeadline : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![(2 : ℤ), ⊤, ⊤, ⊤], ![0, ⊤, ⊤, ⊤]]

/-- A late deadline for `0` only. -/
private def late : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![(10 : ℤ), ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤]]

private theorem waiting_situation {r : Fin 4 → Fin 4 → WithTop ℤ} {ω : Fin 1 → ℤ}
    (h : (waiting r).IsSituation ω) : ∃ w ∈ [(1 : ℤ), 2, 3, 4, 5], ω = fun _ => w := by
  obtain ⟨h₁, h₂⟩ := h 0
  refine ⟨ω 0, ?_, funext fun i => by rw [Subsingleton.elim i 0]⟩
  simp only [waiting] at h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem isDispatchable_waiting :
    ∀ r ∈ [deadlines, oneDeadline, late], (waiting r).IsDispatchable := by
  intro r hr ω hω
  obtain ⟨w, hw, rfl⟩ := waiting_situation hω
  have key : ∀ r ∈ [deadlines, oneDeadline, late], ∀ w ∈ [(1 : ℤ), 2, 3, 4, 5],
      (∀ u v, (waiting r).projection (fun _ => w) u v < 0 →
        (![0, 0, 1, 0] : Fin 4 → ℕ) u < (![0, 0, 1, 0] : Fin 4 → ℕ) v) ∧
      ∀ u v x, 0 ≤ (waiting r).projection (fun _ => w) u v →
        (waiting r).projection (fun _ => w) v x < 0 →
        (waiting r).projection (fun _ => w) u x ≤ (waiting r).projection (fun _ => w) u v +
          (waiting r).projection (fun _ => w) v x ∨ u = x ∧
            0 ≤ (waiting r).projection (fun _ => w) u v +
              (waiting r).projection (fun _ => w) v x := by
    decide +kernel
  obtain ⟨h₁, h₂⟩ := key r hr w hw
  refine isDispatchable_iff_hasVeePaths.mpr (hasVeePaths_of_merge h₁ fun u v x c e hc he h₀ h => ?_)
  have := h₂ u v x (by rw [hc]; exact_mod_cast h₀) (by rw [he]; exact_mod_cast h)
  rw [hc, he] at this
  exact_mod_cast this

/-- For each entry, a duration and a schedule that only this entry forbids. -/
private def without : Slot (Fin 4) (Fin 1) → ℤ × (Fin 4 → ℤ)
  | .inl (2, 0) => (3, ![3, 3, 0, 3])
  | .inl (2, 1) => (3, ![2, 12, 0, 3])
  | .inl (3, 0) => (1, ![2, 1, 0, 1])
  | .inl (3, 1) => (1, ![1, 11, 0, 1])
  | .inr (0, _) => (1, ![0, 1, 0, 1])
  | _ => (1, ![1, 0, 0, 1])

/-- A network is irredundant if every entry alone forbids some schedule. -/
private theorem isIrredundant_waiting {r : Fin 4 → Fin 4 → WithTop ℤ}
    (hd : (waiting r).IsDispatchable) (t : Slot (Fin 4) (Fin 1) → ℤ × (Fin 4 → ℤ))
    (key : ∀ e, (waiting r).entries e ≠ ⊤ → (waiting r).IsSituation (fun _ => (t e).1) ∧
      (∀ i j, ((t e).2 j : WithTop ℤ) ≤ (t e).2 i + (net (waiting r).toSTNU
        (Function.update (waiting r).entries e ⊤)).projection (fun _ => (t e).1) i j) ∧
      ¬ ∀ i j, ((t e).2 j : WithTop ℤ) ≤ (t e).2 i +
        (waiting r).projection (fun _ => (t e).1) i j) : (waiting r).IsIrredundant := by
  refine ⟨hd, fun M h₁ h₂ _ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = net (waiting r).toSTNU m := ⟨_, h₁.eq_net⟩
  refine size_net_le (n := (waiting r).entries) fun e _ hne hme => ?_
  obtain ⟨hω, h₃, h₄⟩ := key e hne
  refine h₄ ((h₂.schedules _ hω _).mp fun i j => (h₃ i j).trans (add_le_add_right ?_ _))
  refine net_mono fun f => ?_
  by_cases hf : f = e
  · subst hf; simp [hme]
  · rw [Function.update_of_ne hf]
    have : m f = (waiting r).entries f ∨ m f = ⊤ := by
      rcases f with ⟨i, j⟩ | ⟨x, k⟩
      · exact h₁.req i j
      · exact h₁.wait x k
    rcases this with h | h <;> simp [h]

private theorem isEquivalent_waiting :
    (waiting deadlines).IsEquivalent (waiting oneDeadline) := by
  refine ⟨rfl, rfl, rfl, rfl, fun ω hω s => ?_⟩
  obtain ⟨w, hw, rfl⟩ := waiting_situation hω
  have key : ∀ w ∈ [(1 : ℤ), 2, 3, 4, 5],
      ∀ r ∈ [(deadlines, oneDeadline), (oneDeadline, deadlines)], ∀ i j,
        (waiting r.1).projection (fun _ => w) i j = (waiting r.2).projection (fun _ => w) i j ∨
        ∃ k, (waiting r.1).projection (fun _ => w) i k +
          (waiting r.1).projection (fun _ => w) k j ≤ (waiting r.2).projection (fun _ => w) i j ∨
        ∃ l, (waiting r.1).projection (fun _ => w) i k + (waiting r.1).projection (fun _ => w) k l +
          (waiting r.1).projection (fun _ => w) l j ≤
            (waiting r.2).projection (fun _ => w) i j := by
    decide +kernel
  have step : ∀ r ∈ [(deadlines, oneDeadline), (oneDeadline, deadlines)],
      (∀ i j, (s j : WithTop ℤ) ≤ s i + (waiting r.1).projection (fun _ => w) i j) →
      ∀ i j, (s j : WithTop ℤ) ≤ s i + (waiting r.2).projection (fun _ => w) i j := by
    intro r hr hs i j
    rcases key w hw r hr i j with h | ⟨k, h | ⟨l, h⟩⟩
    · exact h ▸ hs i j
    · refine le_trans ?_ (add_le_add_right h _)
      rw [← add_assoc]
      exact (hs k j).trans (add_le_add_left (hs i k) _)
    · refine le_trans ?_ (add_le_add_right h _)
      rw [← add_assoc, ← add_assoc]
      exact (hs l j).trans (add_le_add_left ((hs k l).trans (add_le_add_left (hs i k) _)) _)
  exact ⟨step (oneDeadline, deadlines) (by simp), step (deadlines, oneDeadline) (by simp)⟩

/-- **If more than links fix distances, irredundant networks can be too large.** When the link takes
`2`, time-point `0` comes exactly at its end, although it is not linked to it. No entry of the
network with two deadlines for `1` can be removed, but one deadline from `0` does the work of both.
-/
private example : (waiting deadlines).WellFormed ∧
    (∀ k, (waiting deadlines).lower k < (waiting deadlines).upper k) ∧
    ¬ (waiting deadlines).OnlyLinksFix ∧ (waiting deadlines).IsIrredundant ∧
    (waiting deadlines).IsEquivalent (waiting oneDeadline) ∧ (waiting oneDeadline).IsDispatchable ∧
    (waiting oneDeadline).size < (waiting deadlines).size := by
  refine ⟨⟨⟨by decide, by decide, by decide⟩, by decide⟩, by decide, fun h => ?_,
    isIrredundant_waiting (isDispatchable_waiting _ (by simp)) without
      (by unfold STNU.IsSituation; decide +kernel), isEquivalent_waiting,
    isDispatchable_waiting _ (by simp), ?_⟩
  · have hl : ∀ {x y}, (waiting deadlines).IsLinked x y → (x = 0 ↔ y = 0) := by
      intro x y h
      induction h with
      | rel x y h => obtain ⟨_, rfl, rfl⟩ := h; simp [waiting]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨s, hs, hne⟩ := h (fun _ => 2) (by unfold STNU.IsSituation; decide) 0 3
      (fun h => by simpa using hl h) 0
    have h₁ := (hs 0 2).trans
      (add_le_add_right (show _ ≤ ((-2 : ℤ) : WithTop ℤ) by decide +kernel) _)
    have h₂ := (hs 2 3).trans
      (add_le_add_right (show _ ≤ ((2 : ℤ) : WithTop ℤ) by decide +kernel) _)
    have h₃ := (hs 3 0).trans
      (add_le_add_right (show _ ≤ ((0 : ℤ) : WithTop ℤ) by decide +kernel) _)
    norm_cast at h₁ h₂ h₃
    omega
  · simp only [size, Set.encard_eq_coe_toFinset_card]
    decide +kernel

/-- **An entry that made others unnecessary has to stay.** With the deadline of `1` from `0`, the
two deadlines from the link can go. Without all three, `1` can come at any time after its wait. -/
private example : ¬ (waiting deadlines).IsEquivalent (waiting noDeadline) := by
  intro h
  have h₁ := h.schedules (fun _ => 3) (by unfold STNU.IsSituation; decide) ![2, 50, 0, 3]
  exact absurd (h₁.mp (by decide +kernel)) (by decide +kernel)

/-- The conditions of `IsIrredundant.size_le` can be met: with only a late deadline for `0`, all
three entries are needed, and every equivalent dispatchable network has at least three. -/
private example : (waiting late).IsIrredundant ∧ (waiting late).size = 3 ∧
    ∀ M, (waiting late).IsEquivalent M → M.IsDispatchable → 3 ≤ M.size := by
  have h₁ := isIrredundant_waiting (isDispatchable_waiting late (by simp))
    (fun e => match e with
      | .inl _ => (1, ![11, 5, 0, 1])
      | .inr (0, _) => (1, ![0, 5, 0, 1])
      | _ => (1, ![5, 0, 0, 1])) (by unfold STNU.IsSituation; decide +kernel)
  have h₂ : (waiting late).size = 3 := by
    simp only [size, Set.encard_eq_coe_toFinset_card]
    decide +kernel
  refine ⟨h₁, h₂, fun M he hM => h₂ ▸ h₁.size_le ⟨by decide, by decide, by decide⟩
    (by decide) (fun ω hω i j hl a => ?_) he hM⟩
  obtain ⟨w, hw, rfl⟩ := waiting_situation hω
  have key : ∀ w ∈ [(1 : ℤ), 2, 3, 4, 5], ∀ s ∈ [![6, 5, 0, w], ![7, 8, 0, w]], ∀ i j,
      ((s j : ℤ) : WithTop ℤ) ≤ s i + (waiting late).projection (fun _ => w) i j := by
    decide +kernel
  by_contra! hall
  have a₁ := hall _ (key w hw ![6, 5, 0, w] (by simp))
  have a₂ := hall _ (key w hw ![7, 8, 0, w] (by simp))
  have h32 : (waiting late).IsLinked 3 2 := .rel _ _ ⟨0, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> first
    | exact hl (.refl _)
    | exact hl h32
    | exact hl (.symm _ _ h32)
    | (simp at a₁ a₂; omega)

end ExtendedSTNU

end Cslib.Algorithms.TemporalNetworks
