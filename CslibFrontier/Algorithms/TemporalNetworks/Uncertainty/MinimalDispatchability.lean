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
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.VeeProjection
import CslibFrontier.Foundations.Algebra.Order.WithTop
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

* `Entry`, `ExtendedSTNU.entries`: the requirements and waits, in one family.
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

/-- The places for an entry: a requirement between two time-points, or a wait for a link. -/
public abbrev Entry (V K : Type*) := (V × V) ⊕ (V × K)

namespace ExtendedSTNU

/-- All requirements and waits. -/
@[expose] public def entries (N : ExtendedSTNU V K G) : Entry V K → WithTop G :=
  Sum.elim (fun p => N.req p.1 p.2) fun p => N.wait p.1 p.2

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

open ShortestPaths VeeWalk

section

variable [IsOrderedAddMonoid G] {C C' d : V → V → WithTop G} {x y z i j : V} {a b c w : G}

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
    (hd : IsDistanceMatrix d) (hd' : IsDistanceMatrix d') {f : V → G}
    (hf : ∀ k, f (N.tgt k) - f (N.act k) = ω' k - ω k)
    (hxy : N.IsLinked x y) :
    ∃ a : G, d x y ≤ a ∧ d y x ≤ ((-a : G) : WithTop G) ∧
      d' x y ≤ ((a + (f y - f x) : G) : WithTop G) ∧
      d' y x ≤ ((-(a + (f y - f x)) : G) : WithTop G) := by
  induction hxy with
  | rel _ _ hxy =>
    obtain ⟨k, rfl, rfl⟩ := hxy
    have := hf k
    exact ⟨-ω k, h.tgt_act k, by simpa using h.act_tgt k,
      (by grind : -ω k + (f (N.act k) - f (N.tgt k)) = -ω' k) ▸ h'.tgt_act k,
      (by grind : -(-ω k + (f (N.act k) - f (N.tgt k))) = ω' k) ▸ h'.act_tgt k⟩
  | refl _ =>
    exact ⟨0, by simp [hd.self], by simp [hd.self], by simp [hd'.self], by simp [hd'.self]⟩
  | symm x y _ ih =>
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih
    exact ⟨-a, h₂, by simpa using h₁,
      (by grind : -a + (f x - f y) = -(a + (f y - f x))) ▸ h₄,
      (by grind : -(-a + (f x - f y)) = a + (f y - f x)) ▸ h₃⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih₁
    obtain ⟨b, g₁, g₂, g₃, g₄⟩ := ih₂
    exact ⟨a + b, hd.le_add h₁ g₁, (by grind : -(a + b) = -b + -a) ▸ hd.le_add g₂ h₂,
      (by grind : a + b + (f z - f x) = (a + (f y - f x)) + (b + (f z - f y))) ▸ hd'.le_add h₃ g₃,
      (by grind : -(a + b + (f z - f x)) = -(b + (f z - f y)) + -(a + (f y - f x))) ▸
        hd'.le_add g₄ h₄⟩

private theorem Follows.le_zero (h : Follows N ω d) (hd : IsDistanceMatrix d)
    (hxy : Relation.ReflTransGen (Up N) x y) : d x y ≤ ((0 : G) : WithTop G) := by
  induction hxy with
  | refl => exact (hd.self _).le
  | tail _ h' ih =>
    obtain ⟨k, rfl, rfl⟩ := h'
    have := h.pos k
    exact (hd.le_add ih (h.tgt_act k)).trans (by exact_mod_cast (by grind : (0 : G) + -ω k ≤ 0))

private theorem Follows.not_up (h : Follows N ω d) (hd : IsDistanceMatrix d) (k : K) :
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
private theorem Follows.moved (h : Follows N ω d) (hd : IsDistanceMatrix d)
    (ht : Function.Injective N.tgt)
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

private theorem Follows.separate (h : Follows N ω d) (hd : IsDistanceMatrix d)
    (ht : Function.Injective N.tgt)
    (hxy : N.IsLinked x y) (hne : x ≠ y) : ∃ k, ¬ (Relation.ReflTransGen (Up N) x (N.tgt k) ↔
      Relation.ReflTransGen (Up N) y (N.tgt k)) := by
  by_contra! hall
  have stay {a b} (ha : ∀ k, N.tgt k ≠ a) (hab : Relation.ReflTransGen (Up N) a b) : a = b :=
    hab.cases_head.elim id fun ⟨_, ⟨k, hk, _⟩, _⟩ => absurd hk (ha k)
  by_cases hx : ∃ k, N.tgt k = x <;> by_cases hy : ∃ k, N.tgt k = y
  · obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hx, hy
    exact h.not_up hd k (((up_iff ht (y := N.tgt l) hne).mp ((hall l).mpr .refl)).trans
      ((hall k).mp .refl))
  · obtain ⟨k, rfl⟩ := hx
    exact hne (stay (not_exists.mp hy) ((hall k).mp .refl)).symm
  · obtain ⟨k, rfl⟩ := hy
    exact hne (stay (not_exists.mp hx) ((hall k).mpr .refl))
  · exact hne (stay (not_exists.mp hx)
      ((up_iff_of_isLinked ht hxy (not_exists.mp hy)).mpr .refl))

/-- Linked time-points are joined by a vee-path of links. -/
private theorem Follows.vee [Finite V] (h : Follows N ω d) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ C i j) (h₁ : ∀ k, C (N.act k) (N.tgt k) ≤ ω k)
    (h₂ : ∀ k, C (N.tgt k) (N.act k) ≤ ((-ω k : G) : WithTop G)) (ht : Function.Injective N.tgt)
    (hxy : N.IsLinked x y) (hw : d x y = w) : Vee C x y w := by
  have eq₁ k : C (N.act k) (N.tgt k) = ω k :=
    let ⟨c, hc, hck⟩ := WithTop.le_coe_iff.mp (h₁ k)
    have := hd.nonneg_add ((hC _ _).trans_eq hc) (h.tgt_act k)
    hc.trans (by exact_mod_cast (by grind : c = ω k))
  have eq₂ k : C (N.tgt k) (N.act k) = ((-ω k : G) : WithTop G) :=
    let ⟨c, hc, hck⟩ := WithTop.le_coe_iff.mp (h₂ k)
    have := hd.nonneg_add (h.act_tgt k) ((hC _ _).trans_eq hc)
    hc.trans (by exact_mod_cast (by grind : c = -ω k))
  have walk {x r} (hxr : Relation.ReflTransGen (Up N) x r) : ∃ a : G, Walk C (· < 0) x r a ∧
      Walk (fun i j => C j i) (0 ≤ ·) x r (-a) ∧ d r x ≤ ((-a : G) : WithTop G) ∧
      d x r ≤ (a : WithTop G) := by
    induction hxr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .nil _, by simpa using Walk.nil _, by simp [hd.self], by simp [hd.self]⟩
    | head h' _ ih =>
      obtain ⟨k, rfl, rfl⟩ := h'
      obtain ⟨a, g₁, g₂, g₃, g₄⟩ := ih
      have := h.pos k
      exact ⟨-ω k + a, .cons (eq₂ k) (by grind) g₁,
        (by grind : -(-ω k + a) = ω k + -a) ▸ .cons (eq₁ k) this.le g₂,
        (by grind : -(-ω k + a) = -a + ω k) ▸ hd.le_add g₃ (h.act_tgt k),
        hd.le_add (h.tgt_act k) g₄⟩
  obtain ⟨r, hr, hroot⟩ : ∃ r, Relation.ReflTransGen (Up N) x r ∧ ∀ k, N.tgt k ≠ r := by
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image {r | Relation.ReflTransGen (Up N) x r}
      (fun r => {q | Relation.ReflTransGen (Up N) r q}.ncard) (Set.toFinite _) ⟨x, .refl⟩
    refine ⟨r, hr, fun k hk => ?_⟩
    subst hk
    exact (Set.ncard_lt_ncard ⟨fun q hq => Relation.ReflTransGen.head ⟨k, rfl, rfl⟩ hq,
      fun hs => h.not_up hd k (hs Relation.ReflTransGen.refl)⟩).not_ge
        (hmin (N.act k) (hr.tail ⟨k, rfl, rfl⟩))
  obtain ⟨a, a₁, -, a₃, -⟩ := walk hr
  obtain ⟨b, -, b₂, -, b₄⟩ := walk ((up_iff_of_isLinked ht hxy hroot).mp hr)
  have := hd.nonneg_add (hd.le_add a₃ hw.le) b₄
  exact ⟨r, a, -b, a₁, b₂, by grind⟩

/-- If `i` is linked to `u` and `v` to `j`, but `i` not to `j`, then some link moves exactly one of
the two pairs apart. -/
private theorem Follows.exists_separating {u v : V} (h : Follows N ω d) (hd : IsDistanceMatrix d)
    (ht : Function.Injective N.tgt) (li : N.IsLinked i u) (lj : N.IsLinked v j)
    (hij : ¬ N.IsLinked i j) (hne : ¬ (i = u ∧ v = j)) :
    ∃ k, (j = N.act k → Relation.ReflTransGen (Up N) v (N.tgt k)) ∧
      (v = N.act k → Relation.ReflTransGen (Up N) j (N.tgt k)) ∧
      ∀ (f : V → G) (δ : G), (∀ x, Relation.ReflTransGen (Up N) x (N.tgt k) → f x = δ) →
        (∀ x, ¬ Relation.ReflTransGen (Up N) x (N.tgt k) → f x = 0) →
        f u - f i + (f j - f v) = δ ∨ f u - f i + (f j - f v) = -δ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ¬ ((Relation.ReflTransGen (Up N) i (N.tgt k) ↔
      Relation.ReflTransGen (Up N) u (N.tgt k)) ∧ (Relation.ReflTransGen (Up N) v (N.tgt k) ↔
        Relation.ReflTransGen (Up N) j (N.tgt k))) :=
    if h₃ : i = u then
      (h.separate hd ht lj fun h₄ => hne ⟨h₃, h₄⟩).imp fun _ hk h => hk h.2
    else (h.separate hd ht li h₃).imp fun _ hk h => hk h.1
  let P (x : V) : Prop := Relation.ReflTransGen (Up N) x (N.tgt k)
  have up_linked {x y} (hxy : Relation.ReflTransGen (Up N) x y) : N.IsLinked x y := by
    induction hxy with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  have far {x y} (hx : x = i ∨ x = u) (hy : y = j ∨ y = v) (hxy : N.IsLinked x y) : False :=
    hij (.trans _ _ _ (hx.elim (· ▸ .refl _) (· ▸ li))
      (.trans _ _ _ hxy (hy.elim (· ▸ .refl _) (· ▸ lj))))
  have apart {x y} (hx : x = i ∨ x = u) (hy : y = j ∨ y = v) (h₁ : P x) (h₂ : P y) : False :=
    far hx hy (.trans _ _ _ (up_linked h₁) (.symm _ _ (up_linked h₂)))
  have start {x y} (hx : x = i ∨ x = u) (hy : y = j ∨ y = v) (h₁ : y = N.act k) (h₂ : P x) :
      False :=
    far hx hy (h₁ ▸ .trans _ _ _ (up_linked h₂) (.rel _ _ ⟨k, rfl, rfl⟩))
  have hnot := h.not_up hd k
  have no_i {y} (hy : y = j ∨ y = v) (ha : y = N.act k) : ¬ (P v ↔ P j) :=
    fun h => hk ⟨iff_of_false (start (.inl rfl) hy ha) (start (.inr rfl) hy ha), h⟩
  refine ⟨k, fun hj => by_contra fun hv => no_i (.inl rfl) hj (iff_of_false hv (hj.symm ▸ hnot)),
    fun hv => by_contra fun hj => no_i (.inr rfl) hv (iff_of_false (hv.symm ▸ hnot) hj),
    fun f δ f₁ f₂ => ?_⟩
  · have half {x y a b} (hxy : ¬ (P x ↔ P y)) (ha : ∀ z, z = x ∨ z = y → P z → ¬ P a)
        (hb : ∀ z, z = x ∨ z = y → P z → ¬ P b) :
        f y - f x + (f b - f a) = δ ∨ f y - f x + (f b - f a) = -δ := by
      by_cases hx : P x <;> by_cases hy : P y
      · exact absurd (iff_of_true hx hy) hxy
      · rw [f₁ x hx, f₂ y hy, f₂ a (ha x (.inl rfl) hx), f₂ b (hb x (.inl rfl) hx)]
        exact .inr (by grind)
      · rw [f₂ x hx, f₁ y hy, f₂ a (ha y (.inr rfl) hy), f₂ b (hb y (.inr rfl) hy)]
        exact .inl (by grind)
      · exact absurd (iff_of_false hx hy) hxy
    exact if hiu : P i ↔ P u then add_comm (f j - f v) (f u - f i) ▸
      half (fun hvj => hk ⟨hiu, hvj⟩) (fun _ hz h₂ h₁ => apart (.inl rfl) hz.symm h₁ h₂)
        (fun _ hz h₂ h₁ => apart (.inr rfl) hz.symm h₁ h₂)
    else half hiu (fun _ hz => apart hz (.inr rfl)) (fun _ hz => apart hz (.inl rfl))
end Links

/-! ### Changing one entry -/

section Exchange
open ExtendedSTNU
variable [Fintype K] [DecidableEq V] {N : STNU V K G}

/-- The links of `N`, with the requirements and waits `c`. -/
private def net (N : STNU V K G) (c : Entry V K → WithTop G) : ExtendedSTNU V K G where
  toSTNU := { N with req := fun i j => c (.inl (i, j)) }
  wait x k := c (.inr (x, k))

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem entries_net {N : STNU V K G} {c : Entry V K → WithTop G} :
    (net N c).entries = c := by
  funext e
  rcases e with _ | _ <;> rfl

/-- Where an entry starts. -/
private def src : Entry V K → V := Sum.elim Prod.fst Prod.fst

/-- Where an entry ends. -/
private def dst (N : STNU V K G) : Entry V K → V := Sum.elim Prod.snd fun p => N.act p.2

/-- What the entry `r` at `e` contributes to a projection. -/
private def val (ω : K → G) (r : WithTop G) : Entry V K → WithTop G :=
  Sum.elim (fun _ => r) fun p => r ⊔ ((-ω p.2 : G) : WithTop G)

variable {c : Entry V K → WithTop G} {e g : Entry V K} {r t : WithTop G}
  {ω ω' : K → G} {dd : (K → G) → V → V → WithTop G} {k : K} {ε γ : G}

omit [IsOrderedAddMonoid G] in
private theorem le_net {b : WithTop G} : b ≤ (net N c).projection ω x y ↔
    (∀ e : Entry V K, src e = x → dst N e = y → b ≤ val ω (c e) e) ∧
      ∀ k, (N.act k = x → N.tgt k = y → b ≤ ω k) ∧
        (N.act k = y → N.tgt k = x → b ≤ ((-ω k : G) : WithTop G)) := by
  refine le_projection_iff.trans
    ⟨fun ⟨h₁, h₂⟩ => ⟨?_, fun k => ⟨(h₂ k).1, fun h => ((h₂ k).2 h).1⟩⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁ (.inl (x, y)) rfl rfl,
        fun k => ⟨(h₂ k).1, fun h => ⟨(h₂ k).2 h, h₁ (.inr (x, k)) rfl h⟩⟩⟩⟩
  rintro (⟨_, _⟩ | ⟨_, k⟩) rfl rfl
  exacts [h₁, ((h₂ k).2 rfl).2]

omit [IsOrderedAddMonoid G] in
private theorem net_mono {c' : Entry V K → WithTop G} (h : ∀ e, c' e ≤ c e) :
    (net N c').projection ω x y ≤ (net N c).projection ω x y := by
  refine le_net.mpr ⟨fun e h₁ h₂ => ((le_net.mp le_rfl).1 e h₁ h₂).trans ?_, (le_net.mp le_rfl).2⟩
  rcases e with e | e
  · exact h _
  · exact sup_le_sup_right (h _) _

variable [DecidableEq K]

omit [IsOrderedAddMonoid G] in
private theorem net_update_of_ne (h : ¬ (x = src e ∧ y = dst N e)) :
    (net N c).projection ω x y = (net N (Function.update c e r)).projection ω x y :=
  eq_of_forall_le_iff fun _ => le_net.trans <|
    (and_congr_left fun _ => forall_congr' fun f => by
      rcases eq_or_ne f e with rfl | hf
      · exact iff_of_true (fun h₁ h₂ => absurd ⟨h₁.symm, h₂.symm⟩ h)
          fun h₁ h₂ => absurd ⟨h₁.symm, h₂.symm⟩ h
      · rw [Function.update_of_ne hf]).trans le_net.symm

omit [IsOrderedAddMonoid G] in
private theorem net_update_le :
    (net N (Function.update c e r)).projection ω (src e) (dst N e) ≤ val ω r e := by
  simpa using (le_net.mp (le_refl
    ((net N (Function.update c e r)).projection ω (src e) (dst N e)))).1 e rfl rfl

omit [IsOrderedAddMonoid G] in
private theorem min_le_net_update : (net N c).projection ω (src e) (dst N e) ⊓ val ω r e ≤
    (net N (Function.update c e r)).projection ω (src e) (dst N e) :=
  le_net.mpr ⟨fun f h₁ h₂ => by
    rcases eq_or_ne f e with rfl | hf
    · simp
    · exact inf_le_left.trans (Function.update_of_ne hf r c ▸ (le_net.mp le_rfl).1 f h₁ h₂),
    fun k => ⟨fun h₁ h₂ => inf_le_left.trans (((le_net.mp le_rfl).2 k).1 h₁ h₂),
      fun h₁ h₂ => inf_le_left.trans (((le_net.mp le_rfl).2 k).2 h₁ h₂)⟩⟩

/-! ### The exchange step -/

/-- What is known about the links and the distances `dd ω` for the durations `ω`. -/
private structure Setting (N : STNU V K G) (dd : (K → G) → V → V → WithTop G) : Prop where
  pos : ∀ k, 0 < N.lower k
  lt : ∀ k, N.lower k < N.upper k
  inj : Function.Injective N.tgt
  ref : ∀ ω, N.IsSituation ω → IsDistanceMatrix (dd ω)
  linked : ∀ ω, N.IsSituation ω → ∀ i j (a : G), dd ω i j ≤ a →
    dd ω j i ≤ ((-a : G) : WithTop G) → N.IsLinked i j

/-- Lowering the entry of `c` at `e` to `r` gives the network vee-paths. -/
private structure Repairs (N : STNU V K G) (dd : (K → G) → V → V → WithTop G)
    (c : Entry V K → WithTop G) (e : Entry V K) (r : WithTop G) : Prop where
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
  net_mono fun f => by by_cases hf : f = e <;> simp [hf, h.le]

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
    (h₂ : s ≤ N.upper k) : N.IsSituation (Function.update ω k s) := fun l => by
  rcases eq_or_ne l k with rfl | hl <;> simp [*, hω l]

/-- Two different entries between the same time-points, one of them a wait, are not both needed. -/
private theorem Repairs.absurd_of_parallel {x : V} (S : Setting N dd)
    (h : Repairs N dd c (.inr (x, k)) r) (h' : Repairs N dd c g t) (hω : N.IsSituation ω)
    (hsrc : src g = x) (hdst : dst N g = N.act k) (hg : ∀ y, g ≠ .inr (y, k))
    (hvr : val ω r (.inr (x, k) : Entry V K) = ε) (hvt : val ω t g = ε)
    (hv : ¬ Vee ((net N c).projection ω) x (N.act k) ε) : False := by
  have hreg := h.regular x k rfl
  have hoth s l (hl : l ≠ k) : Function.update ω k s l = ω l := by simp [hl]
  have hvg s : val (Function.update ω k s) t g = ε := by
    rcases g with _ | ⟨y, l⟩
    · exact hvt
    · simpa [val, show l ≠ k from fun h => hg y (h ▸ rfl)] using hvt
  simp only [val, Sum.elim_inr] at hvr
  rcases (hω k).1.lt_or_eq with hlo | hlo
  · have hs := isSituation_update hω le_rfl (S.lt k).le
    have hε : ((ε : G) : WithTop G) < ((-N.lower k : G) : WithTop G) :=
      hvr ▸ sup_lt_iff.mpr ⟨hreg, by exact_mod_cast neg_lt_neg hlo⟩
    refine h.absurd_of_shorter S hω hs (hoth _) hv (b := ε) ?_ ?_
      (.inr ⟨le_rfl, rfl, by simpa using hlo.le⟩)
    · have h₁ := (h'.low _ hs (src g) (dst N g)).trans net_update_le
      rwa [hvg, hsrc, hdst] at h₁
    · simp only [val, Sum.elim_inr, Function.update_self]
      exact lt_of_lt_of_le hε le_sup_right
  · have hε : ε = -N.lower k := by
      have : ((ε : G) : WithTop G) = ((-N.lower k : G) : WithTop G) :=
        hvr.symm.trans ((sup_eq_right.mpr (hlo ▸ hreg).le).trans (by rw [← hlo]))
      exact_mod_cast this
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (hreg.trans_le le_top).ne
    have hr : r < -N.lower k := by exact_mod_cast hreg
    let s := min (N.upper k) (-r)
    have h₁ : N.lower k < s := lt_min (S.lt k) (by grind)
    have hs := isSituation_update hω h₁.le (min_le_left _ _)
    subst hsrc
    refine h'.absurd_of_shorter S hω hs (hoth _) (hdst.symm ▸ hv) (b := -s) ?_ ?_ (.inl ?_)
    · rw [hdst]
      refine (h.low _ hs (src g) (N.act k)).trans ((net_update_le (e := .inr (src g, k))).trans ?_)
      simp only [val, Sum.elim_inr, Function.update_self]
      exact sup_le (WithTop.coe_le_coe.mpr (le_neg.mpr (min_le_right _ _))) le_rfl
    · rw [hvg, hε]
      exact_mod_cast neg_lt_neg h₁
    · rw [Function.update_self, ← hlo, abs_of_pos (sub_pos.mpr h₁), hε]
      grind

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
private theorem Follows.val_update {d : V → V → WithTop G} (h : Follows N ω d)
    (hd : IsDistanceMatrix d)
    {a b : G} (s : G) (hε : val ω r e = ε)
    (hup : dst N e = N.act k → Relation.ReflTransGen (Up N) (dst N g) (N.tgt k))
    (hb : d (dst N e) (dst N g) ≤ ((-b : G) : WithTop G)) (hsum : ε = a + γ + b)
    (hγ₁ : γ < 0 → a ≤ 0) (hγ₂ : 0 ≤ γ → 0 ≤ b) : val (Function.update ω k s) r e = ε := by
  rcases e with _ | ⟨x, l⟩
  · exact hε
  rcases eq_or_ne l k with rfl | hl
  · have h₄ := hd.nonneg_add (hd.le_add (h.le_zero hd (hup rfl)) (h.tgt_act l)) hb
    have h₅ := h.pos l
    have h₆ : -ω l ≤ ε := by exact_mod_cast (hε ▸ le_sup_right : ((-ω l : G) : WithTop G) ≤ ε)
    rcases lt_or_ge γ 0 with h | h
    · have := hγ₁ h
      grind
    · have := hγ₂ h
      grind
  · simpa [val, hl] using hε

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
  obtain ⟨s, hs₁, hs₂, hs₃⟩ : ∃ s, N.lower k ≤ s ∧ s ≤ N.upper k ∧ s ≠ ω k :=
    if h₃ : ω k = N.lower k then ⟨N.upper k, (S.lt k).le, le_rfl, h₃ ▸ (S.lt k).ne'⟩
    else ⟨N.lower k, le_rfl, (S.lt k).le, fun h => h₃ h.symm⟩
  have hω' := isSituation_update hω hs₁ hs₂
  have hoth l (hl : l ≠ k) : Function.update ω k s l = ω l := by simp [hl]
  have hdω := S.ref ω hω
  have hdω' := S.ref _ hω'
  let f : V → G := fun x =>
    if Relation.ReflTransGen (Up N) x (N.tgt k) then Function.update ω k s k - ω k else 0
  have hf := (S.follows h hω).moved hdω S.inj hoth
  obtain ⟨a₁, p₁, p₂, p₃, p₄⟩ := (S.follows h hω).shift (S.follows h hω') hdω hdω' (f := f) hf
    (S.linked ω hω _ _ a ha ha')
  obtain ⟨b₁, q₁, q₂, q₃, q₄⟩ := (S.follows h hω).shift (S.follows h hω') hdω hdω' (f := f) hf
    (S.linked ω hω _ _ b hb hb')
  have heq {x y : G} {u v : V} (h₁ : dd ω u v ≤ x) (h₂ : dd ω v u ≤ ((-x : G) : WithTop G))
      (h₃ : dd ω u v ≤ y) (h₄ : dd ω v u ≤ ((-y : G) : WithTop G)) : x = y := by
    have := hdω.nonneg_add h₁ h₄
    have := hdω.nonneg_add h₃ h₂
    grind
  obtain rfl : a₁ = a := heq p₁ p₂ ha ha'
  obtain rfl : b₁ = b := heq q₁ q₂ hb hb'
  have hδ := hk f (s - ω k) (fun x hx => by simp [f, hx]) fun x hx => by simp [f, hx]
  generalize f (src g) - f (src e) = δ₁ at p₃ p₄ hδ
  generalize f (dst N e) - f (dst N g) = δ₂ at q₃ q₄ hδ
  have hs₀ : s - ω k ≠ 0 := sub_ne_zero.mpr hs₃
  have habs : |Function.update ω k s k - ω k| = |δ₁ + δ₂| := by
    rcases hδ with h | h <;> simp [h, abs_sub_comm]
  have hne : δ₁ + δ₂ ≠ 0 := by rcases hδ with h | h <;> grind
  rcases lt_or_gt_of_ne hne with hneg | hpos'
  · refine h.absurd_of_shorter (b := ε + (δ₁ + δ₂)) S hω hω' hoth vε ?_
      (heε s ▸ by exact_mod_cast (by grind : ε + (δ₁ + δ₂) < ε)) (.inl ?_)
    · have := hdω'.le_add (hdω'.le_add p₃
        (((h'.low _ hω' _ _).trans net_update_le).trans_eq (hgγ s))) q₃
      rwa [show a₁ + δ₁ + γ + (b₁ + δ₂) = ε + (δ₁ + δ₂) by grind] at this
    · rw [habs, abs_of_neg hneg]
      grind
  · refine h'.absurd_of_shorter (b := γ - (δ₁ + δ₂)) S hω hω' hoth vγ ?_
      (hgγ s ▸ by exact_mod_cast (by grind : γ - (δ₁ + δ₂) < γ)) (.inl ?_)
    · have := hdω'.le_add (hdω'.le_add p₄
        (((h.low _ hω' _ _).trans net_update_le).trans_eq (heε s))) q₄
      rwa [show -(a₁ + δ₁) + ε + -(b₁ + δ₂) = γ - (δ₁ + δ₂) by grind] at this
    · rw [habs, abs_of_pos hpos']
      grind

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
  obtain ⟨rfl, rfl, hsum⟩ : a' = -a ∧ b' = -b ∧ ε = a + γ + b := ⟨by grind, by grind, by grind⟩
  have li := S.linked ω hω _ _ a ha ha'
  have lj := S.linked ω hω _ _ b hb hb'
  have hij : ¬ N.IsLinked (src e) (dst N e) := fun hl => vε <|
    fol.vee hdω (h.low_base hω) (fun k => (le_net.mp le_rfl).2 k |>.1 rfl rfl)
      (fun k => (le_net.mp le_rfl).2 k |>.2 rfl rfl) S.inj hl dε
  by_cases hsame : src e = src g ∧ dst N g = dst N e
  · obtain ⟨h₃, h₄⟩ := hsame
    obtain rfl : γ = ε := by exact_mod_cast (h₄ ▸ dγ).symm.trans (h₃ ▸ dε)
    rcases e with ⟨i, j⟩ | ⟨i, k⟩
    · rcases g with ⟨u, v⟩ | ⟨u, k⟩
      · simp only [src, dst, Sum.elim_inl] at h₃ h₄
        exact heg (congrArg Sum.inl (Prod.ext h₃ h₄.symm))
      · exact h'.absurd_of_parallel S h hω h₃ h₄.symm (by simp) hγ hε vγ
    · exact h.absurd_of_parallel S h' hω h₃.symm h₄
        (fun _ hy => heg (by
          subst hy
          exact congrArg Sum.inr (Prod.ext h₃ rfl))) hε hγ vε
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

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
/-- Each entry of a part is an entry of the network, or is removed. -/
public theorem IsPart.entries_eq (h : M.IsPart N) (e : Entry V K) :
    M.entries e = N.entries e ∨ M.entries e = ⊤ := by
  rcases e with ⟨i, j⟩ | ⟨x, k⟩
  exacts [h.req i j, h.wait x k]

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
/-- A part of a part is a part. -/
public theorem IsPart.trans {P : ExtendedSTNU V K G} (h : P.IsPart M) (h' : M.IsPart N) :
    P.IsPart N where
  act := h.act.trans h'.act
  tgt := h.tgt.trans h'.tgt
  lower := h.lower.trans h'.lower
  upper := h.upper.trans h'.upper
  req i j := (h.req i j).elim (fun h => h ▸ h'.req i j) .inr
  wait x k := (h.wait x k).elim (fun h => h ▸ h'.wait x k) .inr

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
variable {N : STNU V K G} {M N' : ExtendedSTNU V K G} {n m c : Entry V K → WithTop G}
  {e : Entry V K} {ω : K → G} {dd : (K → G) → V → V → WithTop G}

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem isPart_net (h : ∀ e, m e = n e ∨ m e = ⊤) : (net N m).IsPart (net N n) :=
  ⟨rfl, rfl, rfl, rfl, fun i j => h (.inl (i, j)), fun x k => h (.inr (x, k))⟩

omit [AddCommGroup G] [LinearOrder G] [Fintype K] in
private theorem isPart_net_update [DecidableEq K] :
    (net N (Function.update n e ⊤)).IsPart (net N n) :=
  isPart_net fun f => by by_cases hf : f = e <;> simp [hf]

omit [AddCommGroup G] [Fintype K] in
private theorem le_update_top [DecidableEq K] (f : Entry V K) :
    n f ≤ Function.update n e ⊤ f := by
  by_cases hf : f = e <;> simp [hf]

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] in
private theorem size_net_le
    (h : ∀ e, (∀ i, e ≠ .inl (i, i)) → n e ≠ ⊤ → m e ≠ ⊤) :
    (net N n).size ≤ (net N m).size :=
  add_le_add
    (Set.encard_le_encard fun p hp => ⟨hp.1, h (.inl p) (fun i hi => by
      cases hi
      exact hp.1 rfl) hp.2⟩)
    (Set.encard_le_encard fun p hp => h (.inr p) (by simp) hp)

omit [AddCommGroup G] [LinearOrder G] [Fintype K] in
private theorem size_net_erase [DecidableEq K] (he : ∀ i, e ≠ .inl (i, i)) (hn : n e ≠ ⊤) :
    (net N (Function.update n e ⊤)).size + 1 = (net N n).size := by
  rcases e with p | p
  · have h₁ : {q : V × V | q.1 ≠ q.2 ∧ (net N (Function.update n (.inl p) ⊤)).req q.1 q.2 ≠ ⊤} =
        {q | q.1 ≠ q.2 ∧ (net N n).req q.1 q.2 ≠ ⊤} \ {p} := by
      ext q
      by_cases hq : q = p <;> simp [net, hq]
    simp only [size, h₁]
    rw [add_right_comm, Set.encard_sdiff_singleton_add_one
      (s := {q : V × V | q.1 ≠ q.2 ∧ (net N n).req q.1 q.2 ≠ ⊤})
      ⟨fun h => he p.1 (congrArg Sum.inl (Prod.ext rfl h.symm)), hn⟩]
    simp [net]
  · have h₁ : {q : V × K | (net N (Function.update n (.inr p) ⊤)).wait q.1 q.2 ≠ ⊤} =
        {q | (net N n).wait q.1 q.2 ≠ ⊤} \ {p} := by
      ext q
      by_cases hq : q = p <;> simp [net, hq]
    simp only [size, h₁]
    rw [add_assoc, Set.encard_sdiff_singleton_add_one
      (s := {q : V × K | (net N n).wait q.1 q.2 ≠ ⊤}) hn]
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
private def Fits (N : STNU V K G) (c : Entry V K → WithTop G)
    (dd : (K → G) → V → V → WithTop G) : Prop :=
  ∀ ω, N.IsSituation ω → (∀ i j, dd ω i j ≤ (net N c).projection ω i j) ∧
    HasVees ((net N c).projection ω) (dd ω)

private theorem le_net_inf {b : WithTop G} {x y : V} (h₁ : b ≤ (net N n).projection ω x y)
    (h₂ : b ≤ (net N m).projection ω x y) (h : ∀ f, n f ⊓ m f ≤ c f) :
    b ≤ (net N c).projection ω x y :=
  le_net.mpr ⟨fun f hf₁ hf₂ => by
    have a := le_inf ((le_net.mp h₁).1 f hf₁ hf₂) ((le_net.mp h₂).1 f hf₁ hf₂)
    rcases f with _ | _
    · exact a.trans (h _)
    · exact (sup_inf_right (n (.inr _)) (m (.inr _)) _ ▸ a).trans
        (sup_le_sup_right (h _) _), (le_net.mp h₁).2⟩

variable [IsOrderedAddMonoid G]

private theorem isEquivalent_of_fits [Finite V]
    (hd : ∀ ω, N.IsSituation ω → IsDistanceMatrix (dd ω))
    (hn : Fits N n dd) (hc : Fits N c dd) :
    (net N n).IsEquivalent (net N c) ∧ (net N c).IsDispatchable :=
  ⟨⟨rfl, rfl, rfl, rfl, fun ω hω s => by
    rw [(hc ω hω).2.meets_iff (hc ω hω).1, (hn ω hω).2.meets_iff (hn ω hω).1]⟩,
    fun ω hω => isDispatchable_of_hasVees (hd ω hω) (hc ω hω).1 (hc ω hω).2⟩

/-- Equivalent dispatchable networks have the same shortest distances. -/
private theorem IsEquivalent.exists_fits [Nontrivial G]
    (h : (net N n).IsEquivalent (net N m)) (hn : (net N n).IsDispatchable)
    (hm : (net N m).IsDispatchable) :
    ∃ dd, (∀ ω, N.IsSituation ω → IsDistanceMatrix (dd ω)) ∧ Fits N n dd ∧ Fits N m dd := by
  classical
  have ref ω : ∃ d, N.IsSituation ω → IsDistanceMatrix d ∧
      ((∀ i j, d i j ≤ (net N n).projection ω i j) ∧ HasVees ((net N n).projection ω) d) ∧
        (∀ i j, d i j ≤ (net N m).projection ω i j) ∧ HasVees ((net N m).projection ω) d := by
    by_cases hω : N.IsSituation ω
    · obtain ⟨d, h₁, h₂, h₃, h₄⟩ := exists_isDistanceMatrix (hn ω hω)
      obtain ⟨d', -, g₂, g₃, g₄⟩ := exists_isDistanceMatrix (hm ω hω)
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
  let c : Finset (Entry V K) → Entry V K → WithTop G := fun S f =>
    Function.update n e ⊤ f ⊓ if f ∈ S then m f else ⊤
  have hcn : ∀ S, ∀ f, f ≠ e → c S f ≤ n f := fun S f hf =>
    inf_le_left.trans_eq (Function.update_of_ne hf _ _)
  have hinf S f : n f ⊓ m f ≤ c S f :=
    le_inf (inf_le_left.trans (le_update_top f)) (inf_le_right.trans (by split_ifs <;> simp))
  have low {c : Entry V K → WithTop G} (h : ∀ f, n f ⊓ m f ≤ c f) ω (hω : N.IsSituation ω) i j :
      dd ω i j ≤ (net N c).projection ω i j :=
    le_net_inf ((hN ω hω).1 i j) ((hM ω hω).1 i j) h
  have step (T : Finset (Entry V K)) :
      (∀ ω, N.IsSituation ω → HasVees ((net N (c T)).projection ω) (dd ω)) →
      ∀ ω, N.IsSituation ω → HasVees ((net N (c ∅)).projection ω) (dd ω) := by
    induction T using Finset.induction_on with
    | empty => exact id
    | insert g T hg ih =>
      refine fun hG => ih ?_
      have hins : c (insert g T) = Function.update (c T) g (c T g ⊓ m g) :=
        funext fun f => by by_cases hf : f = g <;> simp [c, hf, hg]
      rcases le_or_gt (c T g) (m g) with hle | hlt
      · exact (Function.update_eq_self g (c T) ▸ inf_eq_left.mpr hle ▸ hins) ▸ hG
      rw [inf_eq_right.mpr hlt.le] at hins
      have heg : e ≠ g := fun h => absurd (h ▸ hlt) (by simp [hme])
      have hle f : n f ⊓ m f ≤ Function.update (c T) e (n e) f := by
        by_cases hf : f = e <;> simp [hf, hinf T f]
      exact fun ω hω => Repairs.exchange S
        ⟨by simp [c, hme], low hle, fun ω hω => (hN ω hω).2.mono (S.ref ω hω)
          (fun i j => net_mono fun f => by by_cases hf : f = e <;> simp [hf, hcn T f])
          (low hle ω hω), fun x k h => h ▸ hn x k (h ▸ hne)⟩
        ⟨hlt.le, hins ▸ low (hinf _), hins ▸ hG,
          fun x k h => h ▸ hm x k (h ▸ (hlt.trans_le le_top).ne)⟩ heg hω
  have hc : c ∅ = Function.update n e ⊤ := funext fun f => by simp [c]
  exact hc ▸ fun ω hω => ⟨low (hinf ∅) ω hω, step Finset.univ (fun ω hω =>
    (hM ω hω).2.mono (S.ref ω hω) (fun _ _ => net_mono fun _ => by simp [c]) (low (hinf _) ω hω))
    ω hω⟩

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
  exacts [absurd rfl h, not_le.mp h']

private theorem projection_regularize {ω : K → G} (hω : N.IsSituation ω) :
    N.regularize.projection ω = N.projection ω := by
  classical
  funext i j
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_projection_iff, le_projection_iff]
  simp only [regularize, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, fun k => ⟨(h₃ k).1, fun hk => ⟨((h₃ k).2 hk).1, ?_⟩⟩⟩,
    fun ⟨h₁, h₃⟩ => ⟨⟨h₁, fun k => ?_⟩, fun k => ⟨(h₃ k).1, fun hk => ⟨((h₃ k).2 hk).1, ?_⟩⟩⟩⟩
  · by_cases hw : ((-N.lower k : G) : WithTop G) ≤ N.wait i k
    · exact (by simpa only [hk, hw, and_self, ↓reduceIte] using h₂ k : b ≤ N.wait i k).trans
        le_sup_left
    · simpa only [hw, ↓reduceIte] using ((h₃ k).2 hk).2
  · split_ifs with h
    exacts [((h₃ k).2 h.1).2.trans
      (sup_le le_rfl ((WithTop.coe_le_coe.mpr (neg_le_neg (hω k).1)).trans h.2)), le_top]
  · split_ifs
    exacts [le_top, ((h₃ k).2 hk).2]

omit [IsOrderedAddMonoid G] in
private theorem size_regularize_le (N : ExtendedSTNU V K G) :
    N.regularize.size ≤ N.size := by
  classical
  let A : Set (V × V) := {p | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤}
  let W : Set (V × K) := {p | N.regularize.wait p.1 p.2 ≠ ⊤}
  let W' : Set (V × K) := {p | N.wait p.1 p.2 ≠ ⊤ ∧ N.regularize.wait p.1 p.2 = ⊤}
  have h₁ : {p : V × V | p.1 ≠ p.2 ∧ N.regularize.req p.1 p.2 ≠ ⊤} ⊆
      A ∪ (fun p : V × K => (p.1, N.act p.2)) '' W' := by
    rintro ⟨i, j⟩ ⟨hne, h⟩
    by_cases h₀ : N.req i j = ⊤
    · suffices ∃ k, N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k ∧ N.wait i k ≠ ⊤ by
        obtain ⟨k, rfl, h₂, h₃⟩ := this
        exact .inr ⟨(i, k), ⟨h₃, ite_eq_left h₂⟩, rfl⟩
      by_contra! hno
      refine h ?_
      simp only [regularize, h₀, top_inf_eq, Finset.inf_eq_top_iff, Finset.mem_univ, true_imp_iff]
      intro k
      split_ifs with hk
      exacts [hno k hk.1 hk.2, rfl]
    · exact .inl ⟨hne, h₀⟩
  have h₂ : W' ∪ W ⊆ {p : V × K | N.wait p.1 p.2 ≠ ⊤} := fun p hp => hp.elim (·.1) fun hp h =>
    hp <| if h' : ((-N.lower p.2 : G) : WithTop G) ≤ N.wait p.1 p.2 then ite_eq_left h'
      else (ite_eq_right h').trans h
  have h₃ : Disjoint W' W := Set.disjoint_left.mpr fun p hp hp' => hp' hp.2
  have h₄ := ((Set.encard_le_encard h₁).trans (Set.encard_union_le _ _)).trans
    (add_le_add_right (Set.encard_image_le (fun p : V × K => (p.1, N.act p.2)) W') _)
  have h₆ := Set.encard_union_eq h₃ ▸ Set.encard_le_encard h₂
  exact (add_le_add_left h₄ _).trans ((add_assoc _ _ _).trans_le (add_le_add_right h₆ _))

end

/-- Every requirement of `N.regularize` comes from an entry of `N`. -/
private theorem exists_slot (N : ExtendedSTNU V K G) (i j : V) : ∃ e : Entry V K, src e = i ∧
    dst N.toSTNU e = j ∧ N.entries e = N.regularize.req i j ∧
      ∀ x k, e = .inr (x, k) → ((-N.lower k : G) : WithTop G) ≤ N.wait x k := by
  classical
  let f : K → WithTop G := fun k =>
    if N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k then N.wait i k else ⊤
  rcases le_or_gt (N.req i j) (Finset.univ.inf f) with h | h
  · exact ⟨.inl (i, j), rfl, rfl, (inf_eq_left.mpr h).symm, by simp⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf Finset.univ
      (Finset.ne_empty_iff_nonempty.mp fun he => by simp [he] at h) f
    have hc : N.act k = j ∧ ((-N.lower k : G) : WithTop G) ≤ N.wait i k :=
      by_contra fun hc => not_top_lt ((hk.trans (ite_eq_right hc)) ▸ h)
    refine ⟨.inr (i, k), rfl, hc.1,
      ((ite_eq_left hc).symm.trans hk.symm).trans (inf_eq_right.mpr h.le).symm, ?_⟩
    rintro _ _ ⟨⟩
    exact hc.2

/-- An entry of `N` that a requirement of `N.regularize` comes from. -/
private noncomputable def slotOf (N : ExtendedSTNU V K G) (i j : V) : Entry V K :=
  (N.exists_slot i j).choose

/-- The entries of `N` that the entries `p` of a part of `N.regularize` come from. -/
private def Kept (N : ExtendedSTNU V K G) (p : Entry V K → WithTop G) (e : Entry V K) : Prop :=
  (∃ i j, p (.inl (i, j)) ≠ ⊤ ∧ N.slotOf i j = e) ∨ ∃ x k, p (.inr (x, k)) ≠ ⊤ ∧ .inr (x, k) = e

open Classical in
/-- The part of `N` that corresponds to the entries `p` of a part of `N.regularize`. -/
private noncomputable def pulled (N : ExtendedSTNU V K G) (p : Entry V K → WithTop G)
    (e : Entry V K) : WithTop G := if N.Kept p e then N.entries e else ⊤

section Pulled
variable {p : Entry V K → WithTop G}

private theorem kept_of_pulled {e : Entry V K} (h : N.pulled p e ≠ ⊤) : N.Kept p e :=
  by_contra fun h' => h (ite_eq_right h')

private theorem entries_of_part (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤) :
    (∀ i j, p (.inl (i, j)) ≠ ⊤ → N.entries (N.slotOf i j) = p (.inl (i, j))) ∧
      ∀ x k, p (.inr (x, k)) ≠ ⊤ → N.entries (.inr (x, k)) = p (.inr (x, k)) := by
  classical
  refine ⟨fun i j h => (N.exists_slot i j).choose_spec.2.2.1.trans ((hp _).resolve_right h).symm,
    fun x k h => ?_⟩
  have h₁ := (hp (.inr (x, k))).resolve_right h
  rw [h₁] at h ⊢
  simp only [entries, regularize, Sum.elim_inr] at h ⊢
  exact (ite_eq_right fun h' => h (ite_eq_left h')).symm

private theorem projection_pulled [IsOrderedAddMonoid G]
    (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤) {ω : K → G} (hω : N.IsSituation ω) :
    (net N.toSTNU (N.pulled p)).projection ω = (net N.toSTNU p).projection ω := by
  classical
  obtain ⟨hr, hw⟩ := entries_of_part hp
  have vt : ∀ e : Entry V K, val ω ⊤ e = ⊤ := fun e => by rcases e <;> simp [val]
  have hv i j (h : p (.inl (i, j)) ≠ ⊤) :
      val ω (N.pulled p (N.slotOf i j)) (N.slotOf i j) = p (.inl (i, j)) := by
    rw [show N.pulled p (N.slotOf i j) = _ from ite_eq_left (.inl ⟨i, j, h, rfl⟩), hr i j h]
    rcases hs : N.slotOf i j with _ | ⟨x, k⟩
    · rfl
    · exact sup_eq_left.mpr (hr i j h ▸ hs ▸ (WithTop.coe_le_coe.mpr (neg_le_neg (hω k).1)).trans
        ((N.exists_slot i j).choose_spec.2.2.2 x k hs))
  have hv' x k (h : p (.inr (x, k)) ≠ ⊤) : N.pulled p (.inr (x, k)) = p (.inr (x, k)) :=
    (ite_eq_left (.inr ⟨x, k, h, rfl⟩)).trans (hw x k h)
  refine funext₂ fun x y => eq_of_forall_le_iff fun b =>
    le_net.trans <| (and_congr_left fun _ => ⟨fun h e h₁ h₂ => ?_, fun h e h₁ h₂ => ?_⟩).trans
      le_net.symm
  · by_cases he : p e = ⊤
    · exact he.symm ▸ (vt e).symm ▸ le_top
    rcases e with ⟨i, j⟩ | ⟨x, k⟩
    · obtain ⟨rfl, rfl⟩ : i = x ∧ j = y := ⟨h₁, h₂⟩
      obtain ⟨h₁, h₂, -⟩ := (N.exists_slot i j).choose_spec
      exact (h (N.slotOf i j) h₁ h₂).trans_eq (hv i j he)
    · exact hv' x k he ▸ h (.inr (x, k)) h₁ h₂
  · by_cases he : N.pulled p e = ⊤
    · exact he.symm ▸ (vt e).symm ▸ le_top
    rcases kept_of_pulled he with ⟨i, j, h₃, rfl⟩ | ⟨x, k, h₃, rfl⟩
    · obtain ⟨h₄, h₅, -⟩ := (N.exists_slot i j).choose_spec
      exact hv i j h₃ ▸ h (.inl (i, j)) (h₄.symm.trans h₁) (h₅.symm.trans h₂)
    · exact hv' x k h₃ ▸ h _ h₁ h₂

private theorem size_pulled_le (hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤)
    (hdiag : ∀ k, ((-N.lower k : G) : WithTop G) ≤ N.wait (N.act k) k →
      N.wait (N.act k) k = ⊤) : (net N.toSTNU (N.pulled p)).size ≤ (net N.toSTNU p).size := by
  classical
  let A : Set (V × V) := {q | q.1 ≠ q.2 ∧ N.pulled p (.inl q) ≠ ⊤}
  let W : Set (V × K) :=
    {q | N.slotOf q.1 (N.act q.2) = .inr q ∧ p (.inl (q.1, N.act q.2)) ≠ ⊤}
  let f : V × K → V × V := fun q => (q.1, N.act q.2)
  have slot {i j e} (h : N.slotOf i j = e) : src e = i ∧ dst N.toSTNU e = j :=
    h ▸ ⟨(N.exists_slot i j).choose_spec.1, (N.exists_slot i j).choose_spec.2.1⟩
  have hf : Set.InjOn f W := by
    rintro ⟨x, k⟩ ⟨h₁, -⟩ ⟨x', k'⟩ ⟨h₂, -⟩ h
    obtain ⟨rfl, h₄⟩ := Prod.mk.inj h
    exact Sum.inr.inj (h₁.symm.trans (h₄ ▸ h₂))
  have hA q (hq : q ∈ A) : N.slotOf q.1 q.2 = .inl q ∧ p (.inl q) ≠ ⊤ :=
    (kept_of_pulled hq.2).elim (fun ⟨i, j, h₃, h₄⟩ =>
      have hq' : q = (i, j) := Prod.ext (slot h₄).1 (slot h₄).2
      ⟨hq'.symm ▸ h₄, hq'.symm ▸ h₃⟩) fun ⟨_, _, _, h₄⟩ => by simp at h₄
  have hdis : Disjoint A (f '' W) :=
    Set.disjoint_left.mpr fun _ hq ⟨_, ⟨h₁, _⟩, h₂⟩ => by simpa [f, h₁, ← h₂] using (hA _ hq).1
  have h₁ : A ∪ f '' W ⊆ {q | q.1 ≠ q.2 ∧ p (.inl q) ≠ ⊤} := by
    rintro _ (hq | ⟨⟨x, k⟩, ⟨h₁, h₂⟩, rfl⟩)
    · exact ⟨hq.1, (hA _ hq).2⟩
    · refine ⟨fun h : x = N.act k => h₂ ?_, h₂⟩
      rw [← (entries_of_part hp).1 _ _ h₂, h₁]
      exact h ▸ hdiag k (h ▸ (N.exists_slot x (N.act k)).choose_spec.2.2.2 _ _ h₁)
  have h₂ : {q : V × K | N.pulled p (.inr q) ≠ ⊤} ⊆ W ∪ {q | p (.inr q) ≠ ⊤} := fun q hq => by
    rcases kept_of_pulled hq with ⟨_, _, h₃, h₄⟩ | ⟨_, _, h₃, h₄⟩
    · obtain ⟨rfl, rfl⟩ := slot h₄
      exact .inl ⟨h₄, h₃⟩
    · exact Sum.inr.inj h₄ ▸ .inr h₃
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
  let e : Entry V K := .inr (N.act k, k)
  have hself : N.IsEquivalent N := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨dd, hd, hn, -⟩ := IsEquivalent.exists_fits (N := N.toSTNU) (n := N.entries)
    (m := N.entries) hself h.1 h.1
  have hle := le_update_top (n := N.entries) (e := e)
  obtain ⟨g₁, g₂⟩ := isEquivalent_of_fits hd hn (c := Function.update N.entries e ⊤) fun ω hω => by
    have low i j := ((hn ω hω).1 i j).trans (net_mono (N := N.toSTNU) (ω := ω) hle)
    refine ⟨low, ?_⟩
    cases hc : (net N.toSTNU N.entries).projection ω (N.act k) (N.act k) with
    | top =>
      have heq : (net N.toSTNU (Function.update N.entries e ⊤)).projection ω =
          (net N.toSTNU N.entries).projection ω := funext₂ fun x y =>
        if hxy : x = src e ∧ y = dst N.toSTNU e then
          hxy.1 ▸ hxy.2 ▸ (top_le_iff.mp (hc.symm.le.trans (net_mono hle))).trans hc.symm
        else (net_update_of_ne hxy).symm
      exact heq ▸ (hn ω hω).2
    | coe c =>
      exact (hn ω hω).2.of_vee hc (hd ω hω) (hn ω hω).1
        (fun _ _ hxy => (net_update_of_ne (e := e) hxy).symm) low
        ((Vee.nil _).mono_right (by exact_mod_cast hc ▸ (hd ω hω).self (N.act k) ▸ (hn ω hω).1 _ _))
  exact (h.2 _ (isPart_net_update (n := N.entries)) g₁ g₂).not_gt (lt_size_of_add_one_eq
    (size_net_erase (N := N.toSTNU) (n := N.entries) (e := e) (by simp [e]) hw) (size_ne_top N))

private theorem isEquivalent_regularize (N : ExtendedSTNU V K G) :
    N.IsEquivalent N.regularize :=
  ⟨rfl, rfl, rfl, rfl, fun ω hω s => by rw [projection_regularize hω]⟩

private theorem IsDispatchable.regularize (h : N.IsDispatchable) : N.regularize.IsDispatchable :=
  fun ω hω => projection_regularize (N := N) hω ▸ h ω hω

omit [IsOrderedAddMonoid G] in
/-- Equivalence is transitive. -/
public theorem IsEquivalent.trans {P : ExtendedSTNU V K G} (h : N.IsEquivalent M)
    (h' : M.IsEquivalent P) : N.IsEquivalent P :=
  ⟨h'.act.trans h.act, h'.tgt.trans h.tgt, h'.lower.trans h.lower, h'.upper.trans h.upper,
    fun ω hω s => (h'.schedules ω (fun k => h.lower ▸ h.upper ▸ hω k) s).trans
      (h.schedules ω hω s)⟩

/-- Parts of `N.regularize` are not smaller than an irredundant `N` either. -/
private theorem IsIrredundant.size_le_of_isPart_regularize [Finite V] [Nontrivial G]
    (h : N.IsIrredundant) {P : ExtendedSTNU V K G}
    (hP : P.IsPart N.regularize) (he : N.IsEquivalent P) (hD : P.IsDispatchable) :
    N.size ≤ P.size := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, P = net N.toSTNU p := ⟨_, hP.eq_net⟩
  have hp : ∀ e, p e = N.regularize.entries e ∨ p e = ⊤ :=
    entries_net (c := p) ▸ hP.entries_eq
  exact (h.2 (net N.toSTNU (N.pulled p))
    (isPart_net (n := N.entries) fun e =>
      if hk : N.Kept p e then .inl (ite_eq_left hk) else .inr (ite_eq_right hk))
    ⟨rfl, rfl, rfl, rfl, fun ω hω s => projection_pulled hp hω ▸ he.schedules ω hω s⟩
    (fun ω hω => projection_pulled hp hω ▸ hD ω hω)).trans
    (size_pulled_le hp fun k _ => h.wait_act k)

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
    have a₁ : s j ≤ s i + a := by exact_mod_cast (hs i j).trans (add_le_add_right h₁ _)
    have a₂ : s i ≤ s j + -a := by exact_mod_cast (hs j i).trans (add_le_add_right h₂ _)
    exact hne (by grind)⟩
  refine size_net_le (n := N.regularize.entries) fun e hdiag hne hme => ?_
  obtain ⟨g₁, g₂⟩ := isEquivalent_of_fits hd hn₁
    (hn₁.erase hm₁ S (isRegular_regularize N) hm hne hme)
  exact ((size_regularize_le N).trans (h.size_le_of_isPart_regularize
    (isPart_net_update (n := N.regularize.entries))
    ((isEquivalent_regularize N).trans g₁) g₂)).not_gt
    (lt_size_of_add_one_eq (size_net_erase (N := N.toSTNU) hdiag hne) (size_ne_top N.regularize))

private theorem follows_sub {ω : K → G} {s : V → G}
    (h : ∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) (hω : ∀ k, 0 < ω k) :
    Follows N.toSTNU ω fun i j => ((s j - s i : G) : WithTop G) where
  pos := hω
  act_tgt k := ForMathlib.WithTop.coe_le_coe_add_iff.mp
    ((h _ _).trans (add_le_add_right (projection_act_tgt k) _))
  tgt_act k := ForMathlib.WithTop.coe_le_coe_add_iff.mp
    ((h _ _).trans (add_le_add_right (projection_tgt_act k) _))

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
/-- Without links, no two time-points are linked. -/
private theorem eq_of_isLinked [IsEmpty K] {x y : V} (h : N.IsLinked x y) : x = y := by
  induction h with
  | rel _ _ h => exact isEmptyElim h.choose
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The distance of linked time-points changes with some link.** Two different linked time-points
have a link `k` such that, if only the duration of `k` may differ between two schedules and the
time-points are at the same distance in both, then the duration of `k` is the same. -/
public theorem exists_duration_eq_of_isLinked {x y : V} (ht : Function.Injective N.tgt)
    (hxy : N.IsLinked x y) (hne : x ≠ y) :
    ∃ k, ∀ {ω ω' : K → G} {s s' : V → G},
      (∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) →
      (∀ i j, (s' j : WithTop G) ≤ s' i + N.projection ω' i j) → (∀ k, 0 < ω k) →
      (∀ k, 0 < ω' k) → (∀ l, l ≠ k → ω' l = ω l) → s y - s x = s' y - s' x → ω' k = ω k := by
  classical
  by_cases h₀ : ∃ (ω : K → G) (s : V → G),
      (∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) ∧ ∀ k, 0 < ω k
  swap
  · obtain ⟨k⟩ : Nonempty K := not_isEmpty_iff.mp fun _ => hne (eq_of_isLinked hxy)
    exact ⟨k, fun h _ hω => absurd ⟨_, _, h, hω⟩ h₀⟩
  obtain ⟨ω₀, s₀, h₀, hω₀⟩ := h₀
  obtain ⟨k, hk⟩ := (follows_sub h₀ hω₀).separate (isDistanceMatrix_sub s₀) ht hxy hne
  refine ⟨k, fun {ω ω' s s'} h h' hω hω' hl hs => ?_⟩
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := (follows_sub h hω).shift (follows_sub h' hω')
    (isDistanceMatrix_sub s) (isDistanceMatrix_sub s')
    (f := fun x => if Relation.ReflTransGen (Up N.toSTNU) x (N.tgt k) then ω' k - ω k else 0)
    ((follows_sub h hω).moved (isDistanceMatrix_sub s) ht hl) hxy
  norm_cast at h₁ h₂ h₃ h₄
  split_ifs at h₃ h₄ <;> grind

omit [IsOrderedAddMonoid G] in
/-- With only one time, there are no links and at most one time-point if only links fix
distances. -/
public theorem OnlyLinksFix.subsingleton [Subsingleton G] (hfix : N.OnlyLinksFix)
    (hlt : ∀ k, N.lower k < N.upper k) : IsEmpty K ∧ Subsingleton V := by
  have hK : IsEmpty K := ⟨fun k => (hlt k).ne (Subsingleton.elim _ _)⟩
  exact ⟨hK, ⟨fun i j => by_contra fun hij => by
    obtain ⟨s, -, hs⟩ := hfix N.lower hK.elim i j (fun h => hij (eq_of_isLinked h)) 0
    exact hs (Subsingleton.elim _ _)⟩⟩

omit [IsOrderedAddMonoid G] in
/-- With only one time, the conditions of `IsIrredundant.size_le` leave no room for entries. -/
public theorem OnlyLinksFix.size_eq_zero [Subsingleton G] (hfix : N.OnlyLinksFix)
    (hlt : ∀ k, N.lower k < N.upper k) (M : ExtendedSTNU V K G) : M.size = 0 := by
  obtain ⟨hK, hV⟩ := hfix.subsingleton hlt
  have h₁ : {p : V × V | p.1 ≠ p.2 ∧ M.req p.1 p.2 ≠ ⊤} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p hp => hp.1 (Subsingleton.elim _ _)
  have h₂ : {p : V × K | M.wait p.1 p.2 ≠ ⊤} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p => hK.elim p.2
  simp [size, h₁, h₂]

/-- **An irredundant network has the fewest entries.** Let the least durations be positive, and
let different links have different ends. If each link can take different durations, and only links
put time-points at a fixed distance, then a dispatchable network from which no requirement or wait
can be removed is as small as every equivalent dispatchable network. -/
public theorem IsIrredundant.size_le (h : N.IsIrredundant) (hN : N.toSTNU.WellFormed)
    (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix) (he : N.IsEquivalent M)
    (hM : M.IsDispatchable) : N.size ≤ M.size := by
  have := finite_of_isDispatchable (h.1 N.lower fun k => ⟨le_rfl, hN.lower_le_upper k⟩)
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact (hfix.size_eq_zero hlt N).trans_le zero_le
  · exact h.size_le_of_nontrivial hN hlt hfix he hM

omit [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
/-- One entry of a network can be removed, unless it has none. -/
private theorem exists_isPart_size_add_one (h : N.size ≠ 0) :
    ∃ M : ExtendedSTNU V K G, M.IsPart N ∧ M.size + 1 = N.size := by
  classical
  suffices ∃ e : Entry V K, (net N.toSTNU (Function.update N.entries e ⊤)).size + 1 = N.size by
    obtain ⟨e, he⟩ := this
    exact ⟨_, isPart_net_update (n := N.entries), he⟩
  by_cases h₁ : {p : V × V | p.1 ≠ p.2 ∧ N.req p.1 p.2 ≠ ⊤} = ∅
  · obtain ⟨p, hp⟩ : {p : V × K | N.wait p.1 p.2 ≠ ⊤}.Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h₂ => h (by simp [size, h₁, h₂])
    exact ⟨.inr p, size_net_erase (n := N.entries) (by simp) hp⟩
  · obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp h₁
    exact ⟨.inl p, size_net_erase (n := N.entries)
      (fun i hi => by
        cases hi
        exact hp.1 rfl) hp.2⟩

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
      Function.update N.entries e ⊤ f ≤ m f := fun f => by
    rcases eq_or_ne f e with rfl | hf
    · simp [hme]
    · rw [Function.update_of_ne hf]
      exact ⟨le_rfl,
        (entries_net (c := m) ▸ h₁.entries_eq f).elim (fun h => h.ge) fun h => h ▸ le_top⟩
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
  have all : (∀ P : ExtendedSTNU V K G, P.IsPart N → N.IsEquivalent P ∧ P.IsDispatchable) →
      N.size ≤ M.size := fun hall => by_contra fun hlt =>
    let ⟨P, hP, hs⟩ := exists_isPart_size_add_one (N := N) (ne_zero_of_lt (not_le.mp hlt))
    hN P hP (hall P hP).1 (hall P hP).2 hs
  by_cases hω : ∃ ω, N.IsSituation ω
  · obtain ⟨ω, hω⟩ := hω
    have := finite_of_isDispatchable (h ω hω)
    rcases subsingleton_or_nontrivial G with hG | hG
    · refine all fun P hP => ⟨⟨hP.act, hP.tgt, hP.lower, hP.upper, fun _ _ _ => ?_⟩,
        fun _ _ => isDispatchable_of_subsingleton _⟩
      have hle (a b : G) (x : WithTop G) : (a : WithTop G) ≤ b + x := by
        cases x with
        | top => simp
        | coe c => exact_mod_cast (Subsingleton.elim a (b + c)).le
      exact iff_of_true (fun _ _ => hle _ _ _) fun _ _ => hle _ _ _
    · exact h.size_le_of_isPart hN h₁ h₂ h₃
  · exact all fun P hP => ⟨⟨hP.act, hP.tgt, hP.lower, hP.upper, fun ω h => absurd ⟨ω, h⟩ hω⟩,
      fun ω h => absurd ⟨ω, fun k => hP.lower ▸ hP.upper ▸ h k⟩ hω⟩

omit [IsOrderedAddMonoid G] in
/-- Every dispatchable network has an irredundant part that is equivalent. -/
public theorem IsDispatchable.exists_isPart_isIrredundant (h : N.IsDispatchable) :
    ∃ M : ExtendedSTNU V K G, M.IsPart N ∧ N.IsEquivalent M ∧ M.IsIrredundant := by
  obtain ⟨M, ⟨h₁, h₂, h₃⟩, hmin⟩ :=
    (InvImage.wf (size (V := V) (K := K) (G := G)) wellFounded_lt).has_min
    {M | M.IsPart N ∧ N.IsEquivalent M ∧ M.IsDispatchable}
    ⟨N, ⟨rfl, rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩, h⟩
  exact ⟨M, h₁, h₂, h₃, fun P p₁ p₂ p₃ => not_lt.mp (hmin P ⟨p₁.trans h₁, h₂.trans p₂, p₃⟩)⟩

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
  have := h₂ u v x (hc.symm ▸ WithTop.coe_nonneg.mpr h₀) (he.symm ▸ WithTop.coe_lt_zero.mpr h)
  rw [hc, he] at this
  exact_mod_cast this

/-- For each entry, a duration and a schedule that only this entry forbids. -/
private def without : Entry (Fin 4) (Fin 1) → ℤ × (Fin 4 → ℤ)
  | .inl (2, 0) => (3, ![3, 3, 0, 3])
  | .inl (2, 1) => (3, ![2, 12, 0, 3])
  | .inl (3, 0) => (1, ![2, 1, 0, 1])
  | .inl (3, 1) => (1, ![1, 11, 0, 1])
  | .inr (0, _) => (1, ![0, 1, 0, 1])
  | _ => (1, ![1, 0, 0, 1])

/-- A network is irredundant if every entry alone forbids some schedule. -/
private theorem isIrredundant_waiting {r : Fin 4 → Fin 4 → WithTop ℤ}
    (hd : (waiting r).IsDispatchable) (t : Entry (Fin 4) (Fin 1) → ℤ × (Fin 4 → ℤ))
    (key : ∀ e, (waiting r).entries e ≠ ⊤ →
      (1 ≤ (t e).1 ∧ (t e).1 ≤ 5) ∧ (t e).2 3 = (t e).2 2 + (t e).1 ∧
      (∀ i j, .inl (i, j) ≠ e → ((t e).2 j : WithTop ℤ) ≤ (t e).2 i + r i j) ∧
      (∀ x, .inr (x, 0) ≠ e → ((t e).2 2 : WithTop ℤ) ≤ (t e).2 x +
        ((waiting r).wait x 0 ⊔ ((-(t e).1 : ℤ) : WithTop ℤ))) ∧
      ¬ ((t e).2 (dst (waiting r).toSTNU e) : WithTop ℤ) ≤
        (t e).2 (src e) + val (fun _ => (t e).1) ((waiting r).entries e) e) :
    (waiting r).IsIrredundant := by
  refine ⟨hd, fun M h₁ h₂ _ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = net (waiting r).toSTNU m := ⟨_, h₁.eq_net⟩
  refine size_net_le (n := (waiting r).entries) fun e _ hne hme => ?_
  obtain ⟨⟨hlo, hhi⟩, h32, hreq, hwait, hforb⟩ := key e hne
  have hM i j : ((t e).2 j : WithTop ℤ) ≤
      (t e).2 i + (net (waiting r).toSTNU m).projection (fun _ => (t e).1) i j := by
    refine ForMathlib.WithTop.coe_le_coe_add_iff.mpr
      (le_net.mpr ⟨fun f hf₁ hf₂ => ?_, fun _ => ⟨?_, ?_⟩⟩)
    · rcases eq_or_ne f e with rfl | hf
      · rcases f with _ | _ <;> simp [hme, val]
      · rcases entries_net (c := m) ▸ h₁.entries_eq f with hmf | hmf
        · rcases f with ⟨u, v⟩ | ⟨x, k⟩
          · obtain ⟨rfl, rfl⟩ : u = i ∧ v = j := ⟨hf₁, hf₂⟩
            exact hmf ▸ ForMathlib.WithTop.coe_le_coe_add_iff.mp (hreq u v hf)
          · obtain rfl := Subsingleton.elim k 0
            obtain ⟨rfl, rfl⟩ : x = i ∧ (2 : Fin 4) = j := ⟨hf₁, hf₂⟩
            exact hmf ▸ ForMathlib.WithTop.coe_le_coe_add_iff.mp (hwait x hf)
        · rcases f with _ | _ <;> simp [hmf, val]
    · rintro rfl rfl
      simp only [waiting]
      exact WithTop.coe_le_coe.mpr (by omega)
    · rintro rfl rfl
      simp only [waiting]
      exact WithTop.coe_le_coe.mpr (by omega)
  have hsched := (h₂.schedules (fun _ => (t e).1) (fun _ => ⟨hlo, hhi⟩) (t e).2).mp hM
  exact hforb ((hsched (src e) (dst (waiting r).toSTNU e)).trans
    (add_le_add_right ((le_net (N := (waiting r).toSTNU)
      (c := (waiting r).entries).mp le_rfl).1 e rfl rfl) _))

private theorem size_waiting (r : Fin 4 → Fin 4 → WithTop ℤ) (S : Finset (Fin 4 × Fin 4))
    (hS : ∀ i j, (i ≠ j ∧ r i j ≠ ⊤) ↔ (i, j) ∈ S) : (waiting r).size = S.card + 2 := by
  have hr : {p : Fin 4 × Fin 4 | p.1 ≠ p.2 ∧ (waiting r).req p.1 p.2 ≠ ⊤} = S := by
    ext ⟨i, j⟩
    exact hS i j
  have hw : {p : Fin 4 × Fin 1 | (waiting r).wait p.1 p.2 ≠ ⊤} =
      ({(0, 0), (1, 0)} : Finset (Fin 4 × Fin 1)) := by
    ext ⟨x, k⟩
    simp only [waiting, Set.mem_ofPred_eq, Finset.mem_coe]
    fin_cases x <;> fin_cases k <;> decide
  simp only [size, hr, hw, Set.encard_coe_eq_coe_finsetCard]
  rfl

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
  have step r (hr : r ∈ [(deadlines, oneDeadline), (oneDeadline, deadlines)])
      (hs : ∀ i j, (s j : WithTop ℤ) ≤ s i + (waiting r.1).projection (fun _ => w) i j) i j :
      (s j : WithTop ℤ) ≤ s i + (waiting r.2).projection (fun _ => w) i j := by
    rcases key w hw r hr i j with h | ⟨k, h | ⟨l, h⟩⟩
    · exact h ▸ hs i j
    · exact (((hs k j).trans (add_le_add_left (hs i k) _)).trans_eq (add_assoc ..)).trans
        (add_le_add_right h _)
    · exact (((hs l j).trans
          (add_le_add_left ((hs k l).trans (add_le_add_left (hs i k) _)) _)).trans_eq
        (by rw [add_assoc, add_assoc, add_assoc])).trans (add_le_add_right h _)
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
    isIrredundant_waiting (isDispatchable_waiting _ (by simp)) without (by decide +kernel),
    isEquivalent_waiting, isDispatchable_waiting _ (by simp), ?_⟩
  · have hl {x y} (h : (waiting deadlines).IsLinked x y) : x = 0 ↔ y = 0 := by
      induction h with
      | rel _ _ h =>
        obtain ⟨_, rfl, rfl⟩ := h
        simp [waiting]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨s, hs, hne⟩ := h (fun _ => 2) (fun _ => by simp [waiting]) 0 3
      (fun h => by simpa using hl h) 0
    have h₁ := (hs 0 2).trans
      (add_le_add_right (show _ ≤ ((-2 : ℤ) : WithTop ℤ) by decide +kernel) _)
    have h₂ := (hs 2 3).trans
      (add_le_add_right (show _ ≤ ((2 : ℤ) : WithTop ℤ) by decide +kernel) _)
    have h₃ := (hs 3 0).trans
      (add_le_add_right (show _ ≤ ((0 : ℤ) : WithTop ℤ) by decide +kernel) _)
    norm_cast at h₁ h₂ h₃
    omega
  · rw [size_waiting oneDeadline {(0, 1), (2, 0), (3, 0)} (by decide),
      size_waiting deadlines {(2, 0), (2, 1), (3, 0), (3, 1)} (by decide)]
    decide

/-- **An entry that made others unnecessary has to stay.** With the deadline of `1` from `0`, the
two deadlines from the link can go. Without all three, `1` can come at any time after its wait. -/
private example : ¬ (waiting deadlines).IsEquivalent (waiting noDeadline) := fun h =>
  let h₁ := h.schedules (fun _ => 3) (fun _ => by simp [waiting]) ![2, 50, 0, 3]
  absurd (h₁.mp (by decide +kernel)) (by decide +kernel)

/-- The conditions of `IsIrredundant.size_le` can be met: with only a late deadline for `0`, all
three entries are needed, and every equivalent dispatchable network has at least three. -/
private example : (waiting late).IsIrredundant ∧ (waiting late).size = 3 ∧
    ∀ M, (waiting late).IsEquivalent M → M.IsDispatchable → 3 ≤ M.size := by
  have h₁ := isIrredundant_waiting (isDispatchable_waiting late (by simp))
    (fun e => match e with
      | .inl _ => (1, ![11, 5, 0, 1])
      | .inr (0, _) => (1, ![0, 5, 0, 1])
      | _ => (1, ![5, 0, 0, 1])) (by decide +kernel)
  have h₂ : (waiting late).size = 3 := by
    rw [size_waiting late {(2, 0)} (by decide)]
    decide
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
    | exact by
        simp at a₁ a₂
        omega

end ExtendedSTNU

end Cslib.Algorithms.TemporalNetworks
