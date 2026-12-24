/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import CslibFrontier.Algorithms.TemporalNetworks.VeeWalk
import Mathlib.Data.Fintype.Order

/-!
# Temporal decoupling with a free choice of edges and reductions

[Hunsberger2002] splits a simple temporal network `D` between agents by repeating one pass: take an
edge between time-points `i` and `j` of different agents whose shortfall
`E i z + E z j - D i j` is positive, where `E` holds the current distances and `z` is the
reference time-point, lower `E i z` and `E z j`, and close the matrix again. Which edge is taken,
how much of the shortfall is removed and how that is divided between the two entries are left open.
`Decoupling.lean` proves that one program of this kind is correct. This file is about all runs.

* **A pass is always possible**, for every edge and every division (`exists_isSplitStep`).
* **The result is a decoupling** when no tight edge has a shortfall, whatever the passes were
  (`isDecoupling_of_isSplit`). An edge is tight if it equals the current distance.
* **The greedy strategy** removes the whole shortfall in each pass. In total it makes at most as
  many passes as there are edges with a shortfall at the start (`length_le_of_greedyStep`), and
  every run can be continued to a decoupling (`exists_isSplit_of_greedyStep`).
* **The less greedy strategy** lowers a shortfall `ζ` by `r * ζ` if `ζ` is greater than `ε`, and
  removes it otherwise. If tight edges start with shortfalls of at most `Z`, it makes in total at
  most `⌈log (Z / ε) / log (1 / (1 - r))⌉ + 1` times as many passes as there are edges with a
  shortfall at the start (`length_le_of_lessGreedyStep_real`), and every run can be continued to a
  decoupling (`exists_isSplit_of_lessGreedyStep`).

The bounds count all passes of a run. They are not claims about running time. Without a strategy, a
run need not end.

## Differences from the source

* The source processes only tight edges. The bounds here also hold if other edges with a shortfall
  are processed, and a run may stop as soon as no tight edge has one.
* `IsSplitStep` does not ask for a shortfall or for a lower entry. The two strategies do. The source
  also bounds the new entries from below; see `Decoupling.lean`.
* There may be any number of agents. For two agents, the source counts at most `2 |T_X| |T_Y|`
  edges, where both sets contain `z`. `ncard_shortfallPairs_le` proves this without `z`.
* Times lie in a linearly ordered commutative group or, for the less greedy strategy, in an ordered
  field, where the source has real times. The bound without logarithms is
  `length_le_of_lessGreedyStep`.
* The conference paper writes the factor in plain brackets, the thesis [Hunsberger2002Thesis] with a
  ceiling. The source proves its bound on the total by bounding the passes of each edge, and that
  step needs the ceiling: in the run at the end, the factor without it is less than `2`, but one
  edge is processed twice. Whether the source's total can fail for `ε ≤ Z` is not settled here,
  because its count of the edges is generous.
* If `Z` is small enough compared with `ε`, the printed factor is `0` or less, although a pass
  may be needed. The ceiling here is that of a natural number, so the factor is at least `1`.
* `Z` is any upper bound for the shortfalls of tight edges, not the greatest of them.
* The rules for choosing an edge and the measure of rigidity are not covered.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.IsSplitStep`: one pass for a given edge and new entries.
* `Cslib.Algorithms.TemporalNetworks.GreedyStep`,
  `Cslib.Algorithms.TemporalNetworks.LessGreedyStep`: a pass with one of the two strategies.
* `Cslib.Algorithms.TemporalNetworks.IsSplit`: no tight edge has a shortfall.

## References

* [Hunsberger, *Algorithms for a temporal decoupling problem in multi-agent
  planning*][Hunsberger2002]: Figure 2, Lemma 14, Theorems 18, 19, 21 and 22, Corollary 23.
* [Hunsberger, *Group decision making and temporal reasoning*][Hunsberger2002Thesis]: Theorems
  5.19, 5.23, 5.26 and 5.28, Corollary 5.29.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths VeeWalk

variable {V ι G : Type*} [DecidableEq V]

section Group

variable [AddCommGroup G] [LinearOrder G]

/-- One pass of the algorithm (Steps 2 to 4 of Figure 2 in [Hunsberger2002]) for the edge from `i`
to `j`: the distances `E` from `i` to `z` and from `z` to `j` are lowered to `a` and `b`, which add
up to at least `D i j`, and `E'` holds the new distances. The edge need not have a shortfall. -/
structure IsSplitStep (z : V) (owner : V → ι) (ks : List V) (D : V → V → WithTop G) (i j : V)
    (a b : G) (E E' : V → V → WithTop G) : Prop where
  /-- The time-points belong to different agents. -/
  not_isLocalPair : ¬ IsLocalPair z owner i j
  /-- The entry into `z` is not raised. -/
  le_left : (a : WithTop G) ≤ E i z
  /-- The entry out of `z` is not raised. -/
  le_right : (b : WithTop G) ≤ E z j
  /-- The new entries are not lower than the edge requires. -/
  le_add : D i j ≤ ((a + b : G) : WithTop G)
  /-- The matrix with the new entries is closed again. -/
  close_eq : close (lowerRef z E i j a b) ks = .inr E'

/-- Some pass leads from `E` to `E'`. -/
@[expose] def SplitStep (z : V) (owner : V → ι) (ks : List V) (D E E' : V → V → WithTop G) : Prop :=
  ∃ i j a b, IsSplitStep z owner ks D i j a b E E'

/-- The algorithm may stop: no tight edge between different agents has a shortfall. An edge is tight
if it equals the current distance. -/
@[expose] def IsSplit (z : V) (owner : V → ι) (D E : V → V → WithTop G) : Prop :=
  ∀ i j, ¬ IsLocalPair z owner i j → E i j = D i j → E i z + E z j ≤ D i j

/-- A pass with the greedy strategy, which removes the whole shortfall of an edge. The shortfall may
be infinite. -/
@[expose] def GreedyStep (z : V) (owner : V → ι) (ks : List V) (D E E' : V → V → WithTop G) :
    Prop :=
  ∃ i j a b, IsSplitStep z owner ks D i j a b E E' ∧ D i j = ((a + b : G) : WithTop G) ∧
    D i j < E i z + E z j

omit [DecidableEq V] in
/-- The edges between different agents that have a shortfall. -/
@[expose] def shortfallPairs (z : V) (owner : V → ι) (D E : V → V → WithTop G) : Set (V × V) :=
  {p | ¬ IsLocalPair z owner p.1 p.2 ∧ D p.1 p.2 < E p.1 z + E z p.2}

variable [IsOrderedAddMonoid G] {z : V} {owner : V → ι} {ks : List V}
  {D E E₀ E' : V → V → WithTop G}

/-- Distances, with `0` on the diagonal. -/
private def ref (E : V → V → WithTop G) (x y : V) : WithTop G := if x = y then 0 else E x y

/-- A path through `z` of weight at most `w`. -/
private def Via (z : V) (E : V → V → WithTop G) (x y : V) (w : G) : Prop :=
  ∃ a b : G, ref E x z ≤ a ∧ ref E z y ≤ b ∧ a + b ≤ w

/-- What holds for all matrices of a run. -/
private structure Inv (z : V) (D E : V → V → WithTop G) : Prop where
  tri : ∀ i j k, E i j ≤ E i k + E k j
  le : ∀ i j, E i j ≤ D i j
  walk : ∀ x y w, E x y = (w : G) → (∃ v ≤ w, Walk D (fun _ => True) x y v) ∨ Via z E x y w

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem ref_of_ne {x y : V} (h : x ≠ y) : ref E x y = E x y := by simp [ref, h]

private theorem isRef (tri : ∀ i j k, E i j ≤ E i k + E k j) : IsRef (ref E) :=
  ⟨fun i => by simp [ref], fun i j k => triangle_zero_diag tri i j k⟩

private theorem ref_le (tri : ∀ i j k, E i j ≤ E i k + E k j) (x y : V) : ref E x y ≤ E x y := by
  unfold ref
  split_ifs with h
  · exact h ▸ zero_le_diag tri x
  · exact le_rfl

/-- The distances of `D` satisfy the invariant. -/
private theorem inv_close (hks : ∀ v, v ∈ ks) (h : close D ks = .inr E) : Inv z D E where
  tri i j k := le_add_of_close_eq_inr h (hks k) i j
  le := le_of_close_eq_inr h
  walk x y w hw := by
    obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr h hw
    exact .inl ⟨_, le_rfl, (walk_of_arcs hp fun _ _ => trivial).1⟩

/-- A pass preserves the invariant: the first arc of a new shortest path that is not an old distance
starts or ends at `z`. -/
private theorem Inv.step (hks : ∀ v, v ∈ ks) (h : Inv z D E) {i j : V} {a b : G}
    (hs : IsSplitStep z owner ks D i j a b E E') : Inv z D E' := by
  have tri : ∀ i j k, E' i j ≤ E' i k + E' k j := fun i j k =>
    le_add_of_close_eq_inr hs.close_eq (hks k) i j
  have hF := le_of_close_eq_inr hs.close_eq
  have hE : ∀ x y, E' x y ≤ E x y := fun x y => (hF x y).trans ((lowerRef_le E i j a b).1 x y)
  have hd := isRef tri
  have hr : ∀ x y, ref E' x y ≤ ref E x y := fun x y => by
    unfold ref
    split_ifs
    · exact le_rfl
    · exact hE x y
  have hrF : ∀ x y, ref E' x y ≤ lowerRef z E i j a b x y := fun x y =>
    (ref_le tri x y).trans (hF x y)
  refine ⟨tri, fun x y => (hE x y).trans (h.le x y), fun x y w hw => ?_⟩
  obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr hs.close_eq hw
  have hW := (walk_of_arcs (R := fun _ => True) hp fun _ _ => trivial).1
  generalize (distanceGraph (lowerRef z E i j a b)).walkWeight p = w at hW
  clear hw hp
  induction hW with
  | nil x => exact .inl ⟨0, le_rfl, .nil x⟩
  | @cons x u y c w hc hR hw ih =>
    have dw := hw.le hd hrF
    have dc : ref E' x u ≤ (c : WithTop G) := (hrF x u).trans_eq hc
    by_cases hx : x = z
    · subst hx
      exact .inr ⟨0, c + w, by simp [hd.self], hd.le_add dc dw, by simp⟩
    by_cases hu : u = z
    · subst hu
      exact .inr ⟨c, w, dc, dw, le_rfl⟩
    have hc' : E x u = c := by simpa [lowerRef, tightenArc, hx, hu] using hc
    rcases h.walk x u c hc' with ⟨v, hv, hv'⟩ | ⟨a', b', ha, hb, hab⟩
    · rcases ih with ⟨v', hv₁, hv₂⟩ | ⟨a', b', ha, hb, hab⟩
      · exact .inl ⟨v + v', add_le_add hv hv₁, hv'.append hv₂⟩
      · exact .inr ⟨c + a', b', hd.le_add dc ha, hb, by grind⟩
    · exact .inr ⟨a', b' + w, (hr _ _).trans ha, hd.le_add ((hr _ _).trans hb) dw, by grind⟩

/-- The idea of Lemma 14: a shortest walk in `D` between different agents passes from one agent to
another at `z` or by a tight edge. So its shortfall is at most `Z` if that of tight edges is. -/
private theorem Inv.via (h : Inv z D E) {Z : G} (hZ : 0 ≤ Z)
    (hS : ∀ i j, ¬ IsLocalPair z owner i j → E i j = D i j →
      E i z + E z j ≤ D i j + Z) {x y : V} {v : G}
    (hw : Walk D (fun _ => True) x y v) (hv : (v : WithTop G) ≤ ref E x y)
    (hxy : ¬ IsLocalPair z owner x y) : Via z E x y (v + Z) := by
  have hd := isRef h.tri
  have hD : ∀ x y, ref E x y ≤ D x y := fun x y => (ref_le h.tri x y).trans (h.le x y)
  induction hw with
  | nil x => exact absurd (.inr (.inr rfl)) hxy
  | @cons x u y c w hc _ hw ih =>
    have dw := hw.le hd hD
    have dc : ref E x u ≤ (c : WithTop G) := (hD x u).trans_eq hc
    by_cases hu : u = z
    · subst hu
      exact ⟨c, w, dc, dw, le_add_of_nonneg_right hZ⟩
    obtain ⟨hx, hy, -⟩ := ne_of_not_isLocalPair hxy
    by_cases ho : owner x = owner u
    · have huy : ¬ IsLocalPair z owner u y := by
        rintro (e | e | e)
        exacts [hu e, hy e, hxy (.inr (.inr (ho.trans e)))]
      have : (w : WithTop G) ≤ ref E u y := by
        have := hv.trans ((hd.tri x y u).trans (add_le_add_left dc _))
        rw [WithTop.coe_add] at this
        exact WithTop.le_of_add_le_add_left WithTop.coe_ne_top this
      obtain ⟨a, b, ha, hb, hab⟩ := ih this huy
      exact ⟨c + a, b, hd.le_add dc ha, hb, by grind⟩
    · have hxu : ¬ IsLocalPair z owner x u := by
        rintro (e | e | e)
        exacts [hx e, hu e, ho e]
      have hne := (ne_of_not_isLocalPair hxu).2.2
      have ht : (c : WithTop G) ≤ E x u := by
        have := hv.trans ((hd.tri x y u).trans (add_le_add_right dw _))
        rw [WithTop.coe_add, ref_of_ne hne] at this
        exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top this
      have := hS x u hxu (le_antisymm (h.le x u) (hc ▸ ht))
      rw [hc, ← WithTop.coe_add] at this
      obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp
        (WithTop.le_coe_iff.mp this).choose_spec.1
      have hab' := (WithTop.le_coe_iff.mp this).choose_spec.2
      exact ⟨a, b + w, by rw [ref_of_ne hx, ha], hd.le_add (by rw [ref_of_ne (Ne.symm hu), hb]) dw,
        by grind⟩

/-- It is enough to look at tight edges, as in Lemma 14. -/
private theorem Inv.add_le (h : Inv z D E) {Z : G} (hZ : 0 ≤ Z)
    (hS : ∀ i j, ¬ IsLocalPair z owner i j → E i j = D i j →
      E i z + E z j ≤ D i j + Z) {i j : V} (hij : ¬ IsLocalPair z owner i j) :
    E i z + E z j ≤ D i j + Z := by
  obtain ⟨hi, hj, hne⟩ := ne_of_not_isLocalPair hij
  refine le_trans ?_ (add_le_add_left (h.le i j) _)
  cases hw : E i j with
  | top => exact le_top
  | coe w =>
    suffices Via z E i j (w + Z) by
      obtain ⟨a, b, ha, hb, hab⟩ := this
      rw [ref_of_ne hi] at ha
      rw [ref_of_ne hj.symm] at hb
      exact (add_le_add ha hb).trans (by exact_mod_cast hab)
    rcases h.walk i j w hw with ⟨v, hv, hW⟩ | ⟨a, b, ha, hb, hab⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := h.via hZ hS hW
        (by rw [ref_of_ne hne, hw]; exact_mod_cast hv) hij
      exact ⟨a, b, ha, hb, hab.trans (add_le_add_left hv _)⟩
    · exact ⟨a, b, ha, hb, hab.trans (le_add_of_nonneg_right hZ)⟩

private theorem inv_of_reflTransGen (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E) :
    Inv z D E ∧ ∃ D₁, close D₁ ks = .inr E := by
  induction h with
  | refl => exact ⟨inv_close hks h₀, _, h₀⟩
  | tail _ hs ih =>
    obtain ⟨i, j, a, b, hs⟩ := hs
    exact ⟨ih.1.step hks hs, _, hs.close_eq⟩

/-- **The algorithm is sound** ([Hunsberger2002], Theorem 19), whatever passes it made: when no
tight edge has a shortfall, the current distances that belong to one agent form a decoupling. -/
theorem isDecoupling_of_isSplit [DecidableEq ι] (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E)
    (hS : IsSplit z owner D E) :
    IsDecoupling z owner D fun i j => if IsLocalPair z owner i j then E i j else ⊤ := by
  obtain ⟨hI, D₁, h₁⟩ := inv_of_reflTransGen hks h₀ h
  refine isDecoupling_ite hks h₁ hI.le fun i j hij => ?_
  simpa using hI.add_le le_rfl (fun i j h hE => by simpa using hS i j h hE) hij

/-- **A pass is always possible** ([Hunsberger2002], Theorem 18), for any edge and any new entries
within the bounds: the network stays consistent. -/
theorem exists_isSplitStep (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E)
    {i j : V} {a b : G} (hij : ¬ IsLocalPair z owner i j) (ha : (a : WithTop G) ≤ E i z)
    (hb : (b : WithTop G) ≤ E z j) (hab : D i j ≤ ((a + b : G) : WithTop G)) :
    ∃ E', IsSplitStep z owner ks D i j a b E E' := by
  obtain ⟨hI, D₁, h₁⟩ := inv_of_reflTransGen hks h₀ h
  obtain ⟨hi, hj, hne⟩ := ne_of_not_isLocalPair hij
  have := exists_isFeasiblePotential_lowerRef hks h₁ hi hj hne ((hI.le i j).trans hab) ha
    (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left] at this
  exact ((exists_isFeasiblePotential_iff_close_eq_inr hks).mp this).imp fun E' h =>
    ⟨hij, ha, hb, hab, h⟩

/-- A pass with the greedy strategy leaves fewer edges with a shortfall. -/
private theorem GreedyStep.ncard_lt [Finite V] (h : GreedyStep z owner ks D E E') :
    (shortfallPairs z owner D E').ncard < (shortfallPairs z owner D E).ncard := by
  obtain ⟨i, j, a, b, hs, hw, hlt⟩ := h
  have hF := le_of_close_eq_inr hs.close_eq
  obtain ⟨hl₀, hl₁, hl₂⟩ := lowerRef_le (z := z) E i j a b
  have hsub : shortfallPairs z owner D E' ⊆ shortfallPairs z owner D E :=
    fun p hp => ⟨hp.1, hp.2.trans_le
      (add_le_add ((hF _ _).trans (hl₀ _ _)) ((hF _ _).trans (hl₀ _ _)))⟩
  refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr
    ⟨(i, j), ⟨hs.not_isLocalPair, hlt⟩, fun h => h.2.not_ge ?_⟩) (Set.toFinite _)
  rw [hw, WithTop.coe_add]
  exact add_le_add ((hF _ _).trans hl₁) ((hF _ _).trans hl₂)

/-- **The greedy strategy** ([Hunsberger2002], Theorem 21): a run has at most as many passes as
there are edges with a shortfall at the start. -/
theorem length_le_of_greedyStep [Finite V] {m : ℕ} {f : ℕ → V → V → WithTop G}
    (hf : ∀ t < m, GreedyStep z owner ks D (f t) (f (t + 1))) :
    m ≤ (shortfallPairs z owner D (f 0)).ncard := by
  induction m generalizing f with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt ((ih (f := fun t => f (t + 1)) fun t ht =>
      hf (t + 1) (Nat.succ_lt_succ ht)).trans_lt (hf 0 (Nat.succ_pos m)).ncard_lt)

omit [DecidableEq V] in
/-- An upper bound for a sum can be divided between the summands. -/
private theorem exists_add_eq_of_le {x y : WithTop G} {w : G} (h : (w : WithTop G) ≤ x + y) :
    ∃ a b : G, (a : WithTop G) ≤ x ∧ (b : WithTop G) ≤ y ∧ a + b = w := by
  cases x with
  | top => cases y with
    | top => exact ⟨w, 0, le_top, le_top, by simp⟩
    | coe b => exact ⟨w - b, b, le_top, le_rfl, by simp⟩
  | coe a =>
    refine ⟨a, w - a, le_rfl, ?_, by simp⟩
    cases y with
    | top => exact le_top
    | coe b => norm_cast at h ⊢; exact sub_le_iff_le_add'.mpr h

/-- **The greedy strategy is complete** ([Hunsberger2002], Corollary 23): every run from the
distances of a network can be continued until no tight edge has a shortfall. By
`isDecoupling_of_isSplit`, that gives a decoupling. -/
theorem exists_isSplit_of_greedyStep (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (GreedyStep z owner ks D) E₀ E) :
    ∃ E', Relation.ReflTransGen (GreedyStep z owner ks D) E E' ∧ IsSplit z owner D E' := by
  have := Fintype.ofList ks hks
  induction hn : (shortfallPairs z owner D E).ncard using Nat.strong_induction_on
    generalizing E with
  | _ n ih =>
    by_cases hS : IsSplit z owner D E
    · exact ⟨E, .refl, hS⟩
    simp only [IsSplit, not_forall, not_le] at hS
    obtain ⟨i, j, hl, -, hlt⟩ := hS
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_add_eq_of_le (hw ▸ hlt.le)
    obtain ⟨E', hE'⟩ := exists_isSplitStep hks h₀
      (h.lift id fun _ _ ⟨i, j, a, b, hs, _⟩ => ⟨i, j, a, b, hs⟩) hl ha hb hw.ge
    have hs : GreedyStep z owner ks D E E' := ⟨i, j, a, b, hE', hw.symm, hlt⟩
    obtain ⟨F, h₁, h₂⟩ := ih _ (hn ▸ hs.ncard_lt) (h.tail hs) rfl
    exact ⟨F, .head hs h₁, h₂⟩

omit [DecidableEq V] [IsOrderedAddMonoid G] in
/-- Between two agents, there are at most `2 |T_X| |T_Y|` edges. Here `T_X` and `T_Y` do not contain
`z`. In the source they do, so its number is larger. -/
theorem ncard_shortfallPairs_le [Finite V] (owner : V → Bool) (D E : V → V → WithTop G) :
    (shortfallPairs z owner D E).ncard ≤
      2 * {v | v ≠ z ∧ owner v = false}.ncard * {v | v ≠ z ∧ owner v = true}.ncard := by
  set X := {v | v ≠ z ∧ owner v = false}
  set Y := {v | v ≠ z ∧ owner v = true}
  have h : shortfallPairs z owner D E ⊆ X ×ˢ Y ∪ Y ×ˢ X := by
    rintro ⟨i, j⟩ ⟨h, -⟩
    simp only [IsLocalPair, not_or] at h
    cases hi : owner i <;> cases hj : owner j <;> simp_all [X, Y]
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_prod, Set.ncard_prod]
  exact le_of_eq (by ring)

end Group

section Field

variable {K : Type*} [Field K] [LinearOrder K]

/-- A pass with the less greedy strategy: the shortfall `ζ` of an edge, which must be finite, is
lowered by `r * ζ` if it is greater than `ε`, and is removed otherwise. -/
@[expose] def LessGreedyStep (z : V) (owner : V → ι) (ks : List V) (D : V → V → WithTop K)
    (ε r : K) (E E' : V → V → WithTop K) : Prop :=
  ∃ i j a b, IsSplitStep z owner ks D i j a b E E' ∧ ∃ w ζ : K, D i j = w ∧ 0 < ζ ∧
    E i z + E z j = ((w + ζ : K) : WithTop K) ∧ a + b = w + ζ - if ε < ζ then r * ζ else ζ

variable [IsStrictOrderedRing K] {z : V} {owner : V → ι} {ks : List V}
  {D E E₀ E' : V → V → WithTop K} {ε r Z : K}

/-- The edge `p` is processed at most `b p` more times: without any passes left it has no shortfall,
and with `c + 1` left, `c` of them bring the shortfall down to `ε`. -/
private def Budget (z : V) (owner : V → ι) (D : V → V → WithTop K) (ε r : K)
    (E : V → V → WithTop K) (b : V × V → ℕ) : Prop :=
  ∀ i j, ¬ IsLocalPair z owner i j → ∀ w : K, D i j = w → ∃ ζ : K,
    E i z + E z j ≤ ((w + ζ : K) : WithTop K) ∧ (b (i, j) = 0 → ζ ≤ 0) ∧
      ∀ c, b (i, j) = c + 1 → ζ * (1 - r) ^ c ≤ ε

/-- Each pass uses up one of the passes left. -/
private theorem Budget.step [Fintype V] (hε : 0 ≤ ε) (hr : r ≤ 1) {b : V × V → ℕ}
    (hb : Budget z owner D ε r E b) (hs : LessGreedyStep z owner ks D ε r E E') :
    ∃ b', Budget z owner D ε r E' b' ∧ ∑ p, b' p + 1 = ∑ p, b p := by
  obtain ⟨i, j, x, y, hs, w, ζ, hw, hζ, hE, hxy⟩ := hs
  have hF := le_of_close_eq_inr hs.close_eq
  obtain ⟨hl₀, hl₁, hl₂⟩ := lowerRef_le (z := z) E i j x y
  obtain ⟨ζ', h₁, h₂, h₃⟩ := hb i j hs.not_isLocalPair w hw
  have hle : ζ ≤ ζ' := by
    rw [hE] at h₁
    have : w + ζ ≤ w + ζ' := by exact_mod_cast h₁
    linarith
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero fun h => absurd (h₂ h) (by linarith)
  have hc' := h₃ c hc
  refine ⟨Function.update b (i, j) c, fun i' j' hl w' hw' => ?_, ?_⟩
  · by_cases hp : (i', j') = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hp
      obtain rfl : w = w' := by rw [hw] at hw'; exact_mod_cast hw'
      refine ⟨x + y - w, ?_, fun h => ?_, fun d h => ?_⟩
      · rw [add_sub_cancel, WithTop.coe_add]
        exact add_le_add ((hF _ _).trans hl₁) ((hF _ _).trans hl₂)
      · obtain rfl : c = 0 := by simpa using h
        rw [ite_eq_right (by simpa using hle.trans (by simpa using hc'))] at hxy
        linarith
      · obtain rfl : c = d + 1 := by simpa using h
        split_ifs at hxy with hεζ
        · calc (x + y - w) * (1 - r) ^ d = ζ * (1 - r) ^ (d + 1) := by rw [hxy]; ring
            _ ≤ ζ' * (1 - r) ^ (d + 1) :=
              mul_le_mul_of_nonneg_right hle (pow_nonneg (sub_nonneg.mpr hr) _)
            _ ≤ ε := hc'
        · rw [show x + y - w = 0 by linarith, zero_mul]
          exact hε
    · obtain ⟨ζ', h₁, h⟩ := hb i' j' hl w' hw'
      refine ⟨ζ', (add_le_add ((hF _ _).trans (hl₀ _ _)) ((hF _ _).trans (hl₀ _ _))).trans h₁, ?_⟩
      simpa [Function.update_of_ne hp] using h
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)),
      ← Finset.add_sum_erase _ b (Finset.mem_univ (i, j)), Function.update_self, hc,
      Finset.sum_congr rfl fun p hp => Function.update_of_ne (Finset.ne_of_mem_erase hp) c b]
    lia

omit [DecidableEq V] [IsStrictOrderedRing K] in
/-- A budget for the start: `k + 1` for each edge with a shortfall. -/
private theorem exists_budget [Fintype V] {k : ℕ}
    (hZ : ∀ i j, ¬ IsLocalPair z owner i j → E i z + E z j ≤ D i j + Z)
    (hk : Z * (1 - r) ^ k ≤ ε) : ∃ b, Budget z owner D ε r E b ∧
      ∑ p, b p = (k + 1) * (shortfallPairs z owner D E).ncard := by
  classical
  refine ⟨fun p => if p ∈ shortfallPairs z owner D E then k + 1 else 0, fun i j hl w hw => ?_, ?_⟩
  · by_cases hp : (i, j) ∈ shortfallPairs z owner D E
    · refine ⟨Z, ?_, by simp [hp], fun c hc => ?_⟩
      · have := hZ i j hl
        rwa [hw] at this
      · obtain rfl : k = c := by simpa [hp] using hc
        exact hk
    · refine ⟨0, ?_, fun _ => le_rfl, by simp [hp]⟩
      rw [add_zero, ← hw]
      by_contra h
      exact hp ⟨hl, not_le.mp h⟩
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
      Set.ncard_eq_toFinset_card']
    simp

omit [DecidableEq V] in
/-- A bound for the shortfalls of tight edges is one for all. -/
private theorem add_le_max (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E)
    (hZ : ∀ i j, ¬ IsLocalPair z owner i j → E i j = D i j → E i z + E z j ≤ D i j + Z) (i j : V)
    (h : ¬ IsLocalPair z owner i j) : E i z + E z j ≤ D i j + (max Z 0 : K) :=
  open scoped Classical in
  (inv_close hks h₀).add_le (le_max_right Z 0) (fun i j hl hE => (hZ i j hl hE).trans
    (add_le_add_right (WithTop.coe_le_coe.mpr (le_max_left Z 0)) _)) h

/-- If `r` is at least `1`, the less greedy strategy is greedy. -/
private theorem LessGreedyStep.greedyStep (hr : 1 ≤ r) (h : LessGreedyStep z owner ks D ε r E E') :
    GreedyStep z owner ks D E E' := by
  obtain ⟨i, j, a, b, hs, w, ζ, hw, hζ, hE, hab⟩ := h
  have h₁ := hs.le_add
  rw [hw] at h₁
  have h₁ : w ≤ a + b := by exact_mod_cast h₁
  have h₂ : a + b = w := by split_ifs at hab <;> nlinarith
  exact ⟨i, j, a, b, hs, by rw [hw, h₂],
    by rw [hw, hE]; exact_mod_cast lt_add_of_pos_right w hζ⟩

/-- **The less greedy strategy**: a run has at most `k + 1` times as many passes as there are edges
with a shortfall at the start, if the shortfalls of tight edges are at most `Z` and `k` reductions
by the fraction `r` bring `Z` down to `ε`. This is [Hunsberger2002], Theorem 22, without logarithms.
-/
theorem length_le_of_lessGreedyStep {k m : ℕ}
    (hk : Z * (1 - r) ^ k ≤ ε) (hks : ∀ v, v ∈ ks) {f : ℕ → V → V → WithTop K}
    (h₀ : close D ks = .inr (f 0))
    (hZ : ∀ i j, ¬ IsLocalPair z owner i j → f 0 i j = D i j →
      f 0 i z + f 0 z j ≤ D i j + Z)
    (hf : ∀ t < m, LessGreedyStep z owner ks D ε r (f t) (f (t + 1))) :
    m ≤ (k + 1) * (shortfallPairs z owner D (f 0)).ncard := by
  have := Fintype.ofList ks hks
  rcases le_total 1 r with hr | hr
  · exact (length_le_of_greedyStep fun t ht => (hf t ht).greedyStep hr).trans
      (Nat.le_mul_of_pos_left _ k.succ_pos)
  rcases lt_or_ge ε 0 with hε | hε
  · -- Then `Z` is negative, no edge has a shortfall, and there is no pass.
    have hZ₀ : Z ≤ 0 := by
      by_contra! h
      exact (hk.trans_lt hε).not_ge (mul_nonneg h.le (pow_nonneg (sub_nonneg.mpr hr) k))
    rcases m.eq_zero_or_pos with rfl | hm
    · exact Nat.zero_le _
    obtain ⟨i, j, a, b, hs, w, ζ, hw, hζ, hE, -⟩ := hf 0 hm
    have h := add_le_max hks h₀ hZ i j hs.not_isLocalPair
    rw [max_eq_right hZ₀, hw, hE] at h
    have : w + ζ ≤ w + 0 := by exact_mod_cast h
    linarith
  have hk : max Z 0 * (1 - r) ^ k ≤ ε := by
    rcases max_choice Z 0 with h | h <;> rw [h]
    · exact hk
    · simpa using hε
  obtain ⟨b, hb, hsum⟩ := exists_budget (add_le_max hks h₀ hZ) hk
  rw [← hsum]
  clear hsum hZ h₀
  induction m generalizing f b with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨b', hb', h⟩ := hb.step hε hr (hf 0 (Nat.succ_pos m))
    have := ih (f := fun t => f (t + 1)) (fun t ht => hf (t + 1) (Nat.succ_lt_succ ht)) b' hb'
    lia

omit [DecidableEq V] in
/-- Finite shortfalls of tight edges have an upper bound. -/
private theorem exists_shortfall_le [Finite V]
    (hfin : ∀ i j, ¬ IsLocalPair z owner i j → D i j ≠ ⊤ → E i j = D i j → E i z + E z j ≠ ⊤) :
    ∃ Z : K, ∀ i j, ¬ IsLocalPair z owner i j → E i j = D i j → E i z + E z j ≤ D i j + Z := by
  obtain ⟨Z, hZ⟩ := Finite.exists_le fun p : V × V =>
    (E p.1 z + E z p.2).untopD 0 - (D p.1 p.2).untopD 0
  refine ⟨Z, fun i j hl hE => ?_⟩
  by_cases hD : D i j = ⊤
  · simp [hD]
  have h := hZ (i, j)
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (hfin i j hl hD hE)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hD
  simp only [← hu, ← hv, WithTop.untopD_coe] at h ⊢
  exact_mod_cast sub_le_iff_le_add'.mp h

/-- **The less greedy strategy is complete** ([Hunsberger2002], Corollary 23) if the shortfalls
of tight edges are finite at the start: every run from the distances of a network can be continued
until no tight edge has a shortfall. By `isDecoupling_of_isSplit`, that gives a decoupling. -/
theorem exists_isSplit_of_lessGreedyStep [Archimedean K] (hε : 0 < ε) (hr₀ : 0 < r) (hr : r ≤ 1)
    (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (hfin : ∀ i j, ¬ IsLocalPair z owner i j → D i j ≠ ⊤ → E₀ i j = D i j → E₀ i z + E₀ z j ≠ ⊤)
    (h : Relation.ReflTransGen (LessGreedyStep z owner ks D ε r) E₀ E) :
    ∃ E', Relation.ReflTransGen (LessGreedyStep z owner ks D ε r) E E' ∧
      IsSplit z owner D E' := by
  have := Fintype.ofList ks hks
  obtain ⟨Z, hZ⟩ := exists_shortfall_le hfin
  have hZ' := add_le_max hks h₀ hZ
  clear hZ hfin
  generalize max Z 0 = Z at hZ'
  have mono : ∀ {E}, Relation.ReflTransGen (LessGreedyStep z owner ks D ε r) E₀ E →
      Relation.ReflTransGen (SplitStep z owner ks D) E₀ E :=
    fun h => h.lift id fun _ _ ⟨i, j, a, b, hs, _⟩ => ⟨i, j, a, b, hs⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Z * (1 - r) ^ k ≤ ε := by
    rcases le_or_gt Z 0 with hZ₀ | hZ₀
    · exact ⟨0, by simpa using hZ₀.trans hε.le⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hZ₀) (sub_lt_self 1 hr₀)
      exact ⟨k, by rw [mul_comm]; exact ((lt_div_iff₀ hZ₀).mp hk).le⟩
  obtain ⟨b, hb⟩ : ∃ b, Budget z owner D ε r E b := by
    clear mono
    induction h with
    | refl => exact (exists_budget hZ' hk).imp fun _ h => h.1
    | tail _ hs ih =>
      obtain ⟨b, hb⟩ := ih
      exact (hb.step hε.le hr hs).imp fun _ h => h.1
  induction hn : ∑ p, b p using Nat.strong_induction_on generalizing E b with
  | _ n ih =>
    by_cases hS : IsSplit z owner D E
    · exact ⟨E, .refl, hS⟩
    simp only [IsSplit, not_forall, not_le] at hS
    obtain ⟨i, j, hl, -, hlt⟩ := hS
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    obtain ⟨ζ', h₁, -⟩ := hb i j hl w hw.symm
    obtain ⟨u, hu, -⟩ := WithTop.le_coe_iff.mp h₁
    obtain ⟨x, y, hx, hy, rfl⟩ := WithTop.add_eq_coe.mp hu
    rw [hu, ← hw] at hlt
    have hlt : w < x + y := by exact_mod_cast hlt
    set R := if ε < x + y - w then r * (x + y - w) else x + y - w with hR
    have hR₀ : 0 ≤ R ∧ R ≤ x + y - w := by
      have : 0 < x + y - w := sub_pos.mpr hlt
      rw [hR]
      split_ifs
      · exact ⟨mul_nonneg hr₀.le this.le, mul_le_of_le_one_left this.le hr⟩
      · exact ⟨this.le, le_rfl⟩
    obtain ⟨E', hE'⟩ := exists_isSplitStep hks h₀ (mono h) (a := x - R) (b := y) hl
      (by rw [← hx]; exact_mod_cast sub_le_self x hR₀.1) hy.le
      (by rw [← hw]; exact_mod_cast (by linarith [hR₀.2] : w ≤ x - R + y))
    have hs : LessGreedyStep z owner ks D ε r E E' :=
      ⟨i, j, _, _, hE', w, x + y - w, hw.symm, sub_pos.mpr hlt, by rw [hu, add_sub_cancel],
        by rw [← hR]; ring⟩
    obtain ⟨b', hb', hsum⟩ := hb.step hε.le hr hs
    obtain ⟨F, hF, hFS⟩ := ih _ (by lia) (h.tail hs) b' hb' rfl
    exact ⟨F, .head hs hF, hFS⟩

/-- **The number of passes of the less greedy strategy** ([Hunsberger2002], Theorem 22): a run has
at most `⌈log (Z / ε) / log (1 / (1 - r))⌉ + 1` times as many passes as there are edges with a
shortfall at the start. For two agents, `ncard_shortfallPairs_le` bounds the number of those edges.
-/
theorem length_le_of_lessGreedyStep_real {D : V → V → WithTop ℝ} {ε r Z : ℝ} {m : ℕ}
    (hε : 0 < ε) (hr₀ : 0 < r) (hr : r < 1) (hks : ∀ v, v ∈ ks)
    {f : ℕ → V → V → WithTop ℝ} (h₀ : close D ks = .inr (f 0))
    (hZ : ∀ i j, ¬ IsLocalPair z owner i j → f 0 i j = D i j →
      f 0 i z + f 0 z j ≤ D i j + Z)
    (hf : ∀ t < m, LessGreedyStep z owner ks D ε r (f t) (f (t + 1))) :
    m ≤ (⌈Real.log (Z / ε) / Real.log (1 / (1 - r))⌉₊ + 1) *
      (shortfallPairs z owner D (f 0)).ncard := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr
  refine length_le_of_lessGreedyStep ?_ hks h₀ hZ hf
  rcases le_or_gt Z 0 with hZ₀ | hZ₀
  · exact (mul_nonpos_of_nonpos_of_nonneg hZ₀ (pow_nonneg h1.le _)).trans hε.le
  have h2 := (div_le_iff₀ (Real.log_pos ((one_lt_div h1).mpr (sub_lt_self 1 hr₀)))).mp
    (Nat.le_ceil (Real.log (Z / ε) / Real.log (1 / (1 - r))))
  rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_pow, one_pow,
    div_le_div_iff₀ hε (by positivity), one_mul] at h2
  exact h2

end Field

/-! ### Example

Agent `false` owns time-point `1` and agent `true` owns `2`. The edge from `1` to `2` has the entry
`0`, and the distances through `0` add up to `4`. With `ε = 3` and `r = 1 / 2`, the first pass
lowers the shortfall from `4` to `2` and the second removes it. This run processes the
edge twice, although `log (4 / 3) / log 2 + 1 < 2`. -/

private def net (a : ℚ) : Fin 3 → Fin 3 → WithTop ℚ := ![![0, ⊤, a], ![a, 0, 0], ![⊤, ⊤, 0]]

private theorem close_net {a : ℚ} (ha : 0 ≤ a) : close (net a) [0, 1, 2] = .inr (net a) := by
  refine close_eq_inr_self (fun i j k => ?_) _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [net, ← WithTop.coe_add, add_nonneg ha ha]

private theorem net_step {a b : ℚ} (hb₀ : 0 ≤ b) (hba : b < a)
    (h : b + b = a + a - if (3 : ℚ) < a + a then 1 / 2 * (a + a) else a + a) :
    LessGreedyStep 0 ![false, false, true] [0, 1, 2] (net 2) 3 (1 / 2) (net a) (net b) := by
  refine ⟨1, 2, b, b, ⟨by decide, by simpa [net] using hba.le, by simpa [net] using hba.le, ?_, ?_⟩,
    0, a + a, rfl, by linarith, by simp [net], by simpa using h⟩
  · simpa [net] using (by exact_mod_cast add_nonneg hb₀ hb₀ : (0 : WithTop ℚ) ≤ b + b)
  · have : lowerRef 0 (net a) 1 2 b b = net b := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [lowerRef, tightenArc, net, hba.le]
    rw [this, close_net hb₀]

private example : ∃ f : ℕ → Fin 3 → Fin 3 → WithTop ℚ,
    close (net 2) [0, 1, 2] = .inr (f 0) ∧
    ∀ t < 2, LessGreedyStep 0 ![false, false, true] [0, 1, 2] (net 2) 3 (1 / 2)
      (f t) (f (t + 1)) :=
  ⟨fun t => net (2 - t), by simpa using close_net zero_le_two, fun t ht => by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by lia
    all_goals exact net_step (by norm_num) (by norm_num) (by norm_num)⟩

end Cslib.Algorithms.TemporalNetworks
