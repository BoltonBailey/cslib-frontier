/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.MinimalDispatchability
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
public import Mathlib.Data.Fin.VecNotation

/-!
# Removing entries from networks with uncertain durations

A dispatchable network with uncertain durations can be executed by looking at neighbouring
time-points only, and every requirement and wait costs time then. This file decides whether the
network can do without a given entry, and removes entries until none can go.

## Main definitions

* `ExtendedSTNU.without`: the network without one entry.
* `ExtendedSTNU.canRemove`: the test for one entry. It compares a requirement with the worst-case
  distance in the network without it. For a wait, the duration of its link is fixed first.
* `ExtendedSTNU.shrink`: goes through a list of entries once and removes those that pass the test.

## Main results

* `ExtendedSTNU.IsDispatchable.canRemove_iff`: the test is exact.
* `ExtendedSTNU.IsDispatchable.shrink`: the result is an equivalent irredundant part.
* `ExtendedSTNU.IsDispatchable.size_shrink_le`: if every link can take different durations and only
  links fix distances, no equivalent dispatchable network has fewer entries.

## The test for waits

A wait of `x` for the link `k` asks for a path from `x` to the start of `k` that is at most as long
as the greater of the wait and minus the duration of `k`. This depends on the duration. It is enough
to look at the one duration `t` for which the two are equal, or at the closest one that is allowed.
If the link takes longer, a vee-path to its start does not get longer, and if it takes less time,
then by no more than the difference (`vee_projection`).

## Differences from the source

[HunsbergerPosenato2024Minimal][HunsbergerPosenato2024Minimal] addresses the same problem with
Algorithm 1. This is another algorithm.

* The source adds stand-in edges, removes ordinary edges that are then unnecessary, and at the end
  the remaining stand-ins and some waits. The step for ordinary edges can also insert others. Here
  entries are only removed, one at a time, and the test is repeated on the network that is left.
* The source states that its result has a minimal number of edges (Theorem 6). Here the result is
  always irredundant, and has the fewest entries under the assumptions of `IsIrredundant.size_le`.
  If more than links fix distances, the size can depend on the order of the list; see the examples.
* The source may also move edges between time-points at a fixed distance, and it replaces some
  waits. Here all entries that remain are those of the given network.
* Times are in any linearly ordered commutative group, for most results a nontrivial one. The source
  has real numbers.
* The source shows a running time of `O(k * n ^ 3)`. There is no claim about running time here. For
  networks with integer bounds in which only links fix distances and every link can take different
  durations, `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval` gives a word-RAM
  program with cubic time.

## References

* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal], Algorithms 1-3 and Theorems 5
  and 6.
-/

namespace Cslib.Algorithms.TemporalNetworks.ExtendedSTNU

open ShortestPaths VeeWalk

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V]

/-- The network without one entry. -/
@[expose] public def without [DecidableEq K] (N : ExtendedSTNU V K G) (e : Entry V K) :
    ExtendedSTNU V K G where
  __ := N
  req i j := if e = .inl (i, j) then ⊤ else N.req i j
  wait x k := if e = .inr (x, k) then ⊤ else N.wait x k

/-- The network with only one duration `t` for the link `k`. -/
@[expose] public def withDuration [DecidableEq K] (N : ExtendedSTNU V K G) (k : K) (t : G) :
    ExtendedSTNU V K G where
  __ := N
  lower := Function.update N.lower k t
  upper := Function.update N.upper k t

/-- Whether the network can do without one entry. For a wait it is enough to look at the duration of
its link that is closest to the time to wait. -/
@[expose] public def canRemove [Fintype V] [DecidableEq K] (N : ExtendedSTNU V K G) (ks : List V) :
    Entry V K → Bool
  | .inl (i, j) => decide ((N.without (.inl (i, j))).worstDist ks i j ≤ N.req i j)
  | .inr (x, k) =>
    match N.wait x k with
    | ⊤ => true
    | (q : G) =>
      let t := max (N.lower k) (min (N.upper k) (-q))
      decide (((N.without (.inr (x, k))).withDuration k t).worstDist ks x (N.act k) ≤
        ((max q (-t) : G) : WithTop G))

/-- Goes through the entries `es` once and removes each that the network can do without. -/
@[expose] public def shrink [Fintype V] [DecidableEq K] (ks : List V) :
    List (Entry V K) → ExtendedSTNU V K G → ExtendedSTNU V K G
  | [], N => N
  | e :: es, N => shrink ks es (if N.canRemove ks e then N.without e else N)

variable [IsOrderedAddMonoid G] {N : ExtendedSTNU V K G} {ω : K → G} {ks : List V} {x z : V}
  {dd : (K → G) → V → V → WithTop G}

/-! ### Removing one entry -/

section Without
variable [DecidableEq K] {e : Entry V K} {M : ExtendedSTNU V K G}

omit [IsOrderedAddMonoid G] [DecidableEq K] in
private theorem projection_mono (h₁ : M.act = N.act) (h₂ : M.tgt = N.tgt)
    (h₃ : ∀ i j, N.req i j ≤ M.req i j) (h₄ : ∀ x k, N.wait x k ≤ M.wait x k) (x z : V) :
    N.projection ω x z ≤ M.projection ω x z := by
  have h := le_projection_iff.mp (le_refl (N.projection ω x z))
  refine le_projection_iff.mpr ⟨h.1.trans (h₃ x z), fun k => ?_⟩
  rw [h₁, h₂]
  exact ⟨(h.2 k).1, fun ha => ⟨((h.2 k).2 ha).1, ((h.2 k).2 ha).2.trans
    (sup_le_sup_right (h₄ x k) _)⟩⟩

omit [IsOrderedAddMonoid G] [DecidableEq K] in
/-- A part of a network has no smaller distances for fixed durations. -/
public theorem IsPart.projection_le (h : M.IsPart N) (x z : V) :
    N.projection ω x z ≤ M.projection ω x z :=
  projection_mono h.act h.tgt (fun i j => (h.req i j).elim (fun h => h.ge) fun h => h ▸ le_top)
    (fun x k => (h.wait x k).elim (fun h => h.ge) fun h => h ▸ le_top) x z

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Fintype K] in
/-- A network without an entry is a part of it. -/
public theorem isPart_without (N : ExtendedSTNU V K G) (e : Entry V K) :
    (N.without e).IsPart N where
  act := rfl
  tgt := rfl
  lower := rfl
  upper := rfl
  req i j :=
    if h : e = .inl (i, j) then .inr (ite_eq_left h) else .inl (ite_eq_right h)
  wait x k :=
    if h : e = .inr (x, k) then .inr (ite_eq_left h) else .inl (ite_eq_right h)

omit [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] [DecidableEq K] in
/-- A part of a well-formed network is well-formed. -/
public theorem IsPart.wellFormed (h : M.IsPart N) (hN : N.WellFormed) : M.WellFormed where
  lower_pos := h.lower ▸ hN.lower_pos
  lower_le_upper := h.lower ▸ h.upper ▸ hN.lower_le_upper
  tgt_injective := h.tgt ▸ hN.tgt_injective
  wait_neg x k hw := (h.wait x k).elim (fun h' => h' ▸ hN.wait_neg x k (h' ▸ hw)) (absurd · hw)

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] [DecidableEq K] in
private theorem IsPart.isSituation (h : M.IsPart N) : M.IsSituation ω ↔ N.IsSituation ω := by
  simp only [STNU.IsSituation, h.lower, h.upper]

omit [DecidableEq K] in
/-- A network between two equivalent dispatchable networks. -/
private theorem IsPart.between [Finite V] [Nontrivial G] {B : ExtendedSTNU V K G} (h₁ : M.IsPart B)
    (h₂ : B.IsPart N) (h : N.IsEquivalent M) (hN : N.IsDispatchable) (hM : M.IsDispatchable) :
    N.IsEquivalent B ∧ B.IsDispatchable := by
  have key : ∀ ω, N.IsSituation ω → ∃ d, IsDistanceMatrix d ∧ (∀ i j, d i j ≤ N.projection ω i j) ∧
      HasVees (N.projection ω) d ∧ HasVees (B.projection ω) d := fun ω hω => by
    obtain ⟨d, g₁, g₂, g₃, g₄⟩ := exists_isDistanceMatrix (hN ω hω)
    obtain ⟨d', -, k₂, k₃, k₄⟩ :=
      exists_isDistanceMatrix (hM ω ((h₁.isSituation.trans h₂.isSituation).mpr hω))
    have hs := h.schedules ω hω
    obtain rfl : d = d' := funext₂ fun i j => le_antisymm
      (g₄ d' (fun s hs' => (k₃.meets_iff k₂).mp ((hs s).mpr hs')) i j)
      (k₄ d (fun s hs' => (g₃.meets_iff g₂).mp ((hs s).mp hs')) i j)
    exact ⟨d, g₁, g₂, g₃, k₃.mono g₁ h₁.projection_le
      fun i j => (g₂ i j).trans (h₂.projection_le i j)⟩
  exact ⟨⟨h₂.act, h₂.tgt, h₂.lower, h₂.upper, fun ω hω s =>
      let ⟨_, _, g₂, g₃, g₄⟩ := key ω hω
      (g₄.meets_iff fun i j => (g₂ i j).trans (h₂.projection_le i j)).trans (g₃.meets_iff g₂).symm⟩,
    fun ω hω =>
      let ⟨_, g₁, g₂, _, g₄⟩ := key ω (h₂.isSituation.mp hω)
      isDispatchable_of_hasVees g₁ (fun i j => (g₂ i j).trans (h₂.projection_le i j)) g₄⟩

omit [DecidableEq K] in
/-- If only one entry changes, and a vee-path does its work, nothing is lost. -/
public theorem Dists.removable [Finite V] {i j : V} {v : (K → G) → WithTop G} (D : N.Dists dd)
    (h : M.IsPart N) (hne : ∀ ω x z, ¬ (x = i ∧ z = j) → M.projection ω x z = N.projection ω x z)
    (heq : ∀ ω, M.projection ω i j ⊓ v ω ≤ N.projection ω i j)
    (hv : ∀ ω, N.IsSituation ω → ∀ c : G, v ω ≤ c → Vee (M.projection ω) i j c) :
    N.IsEquivalent M ∧ M.IsDispatchable := by
  have key : ∀ ω, N.IsSituation ω → HasVees (M.projection ω) (dd ω) := by
    intro ω hω
    have low := fun i j => (D.le ω hω i j).trans (h.projection_le i j)
    by_cases hM : M.projection ω i j ≤ N.projection ω i j
    · exact (D.vees ω hω).mono (D.ref ω hω)
        (fun x z => if hxz : x = i ∧ z = j then hxz.1 ▸ hxz.2 ▸ hM else (hne ω x z hxz).le) low
    · have hN : v ω ≤ N.projection ω i j := (inf_le_iff.mp (heq ω)).resolve_left hM
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (not_le.mp hM))
      exact (D.vees ω hω).of_vee hc.symm (D.ref ω hω) (D.le ω hω) (hne ω) low
        (hv ω hω c (hN.trans hc.ge))
  exact ⟨⟨h.act, h.tgt, h.lower, h.upper, fun ω hω s =>
      ((key ω hω).meets_iff fun i j => (D.le ω hω i j).trans (h.projection_le i j)).trans
        ((D.vees ω hω).meets_iff (D.le ω hω)).symm⟩,
    fun ω hω => isDispatchable_of_hasVees (D.ref ω (h.isSituation.mp hω))
      (fun i j => (D.le ω (h.isSituation.mp hω) i j).trans (h.projection_le i j))
      (key ω (h.isSituation.mp hω))⟩

omit [IsOrderedAddMonoid G] in
/-- The lower bounds of an entry for fixed durations, in a network without `e`. -/
public theorem le_projection_without {b : WithTop G} : b ≤ (N.without e).projection ω x z ↔
    (e ≠ .inl (x, z) → b ≤ N.req x z) ∧ ∀ k, (N.act k = x → N.tgt k = z → b ≤ ω k) ∧
      (N.act k = z → (N.tgt k = x → b ≤ ((-ω k : G) : WithTop G)) ∧
        (e ≠ .inr (x, k) → b ≤ N.wait x k ⊔ ((-ω k : G) : WithTop G))) := by
  rw [le_projection_iff]
  refine and_congr ?_ (forall_congr' fun k => and_congr Iff.rfl (forall_congr' fun _ =>
    and_congr Iff.rfl ?_))
  · by_cases h : e = .inl (x, z) <;> simp [without, h]
  · by_cases h : e = .inr (x, k) <;> simp [without, h]

omit [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
private theorem WellFormed.withDuration (h : N.WellFormed) (k : K) {t : G} (ht : 0 < t) :
    (N.withDuration k t).WellFormed where
  lower_pos l := by
    rcases eq_or_ne l k with rfl | hl <;> simp [ExtendedSTNU.withDuration, *, h.lower_pos l]
  lower_le_upper l := by
    rcases eq_or_ne l k with rfl | hl <;> simp [ExtendedSTNU.withDuration, *, h.lower_le_upper l]
  tgt_injective := h.tgt_injective
  wait_neg := h.wait_neg

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
/-- The durations with only `t` for the link `k`. -/
private theorem isSituation_withDuration {k : K} {t : G} (h₁ : N.lower k ≤ t) (h₂ : t ≤ N.upper k) :
    (N.withDuration k t).IsSituation ω ↔ N.IsSituation ω ∧ ω k = t := by
  refine ⟨fun h => ?_, fun ⟨h, hk⟩ l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [ExtendedSTNU.withDuration, *, h l]⟩
  have hk : ω k = t :=
    have ⟨a, b⟩ : t ≤ ω k ∧ ω k ≤ t := by simpa [ExtendedSTNU.withDuration] using h k
    le_antisymm b a
  exact ⟨fun l => by
    rcases eq_or_ne l k with rfl | hl
    · exact hk ▸ ⟨h₁, h₂⟩
    · simpa [ExtendedSTNU.withDuration, hl] using h l, hk⟩

omit [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] [DecidableEq K] in
private theorem clamp_bounds (hN : N.WellFormed) {k : K} {q t : G}
    (ht : t = max (N.lower k) (min (N.upper k) (-q))) : N.lower k ≤ t ∧ t ≤ N.upper k :=
  ht ▸ ⟨le_max_left _ _, max_le (hN.lower_le_upper k) (min_le_left _ _)⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
private theorem isSituation_update (hω : N.IsSituation ω) {k : K} {t : G}
    (h₁ : N.lower k ≤ t) (h₂ : t ≤ N.upper k) : N.IsSituation (Function.update ω k t) := fun l => by
  rcases eq_or_ne l k with rfl | hl <;> simp [*, hω l]

/-- With the duration `t` of the link `k`, a wait of `x` for `k` can be replaced for all durations
if it can for that one. -/
public theorem vee_of_update {M : ExtendedSTNU V K G} (D : N.Dists dd) (hN : N.WellFormed)
    (h : M.IsPart N) (hω : N.IsSituation ω) {k : K} {q t : G}
    (ht : t = max (N.lower k) (min (N.upper k) (-q)))
    (hv : Vee (M.projection (Function.update ω k t)) x (N.act k) (max q (-t))) :
    Vee (M.projection ω) x (N.act k) (max q (-ω k)) := by
  obtain ⟨h₁, h₂⟩ := clamp_bounds hN ht
  have hω' := isSituation_update hω h₁ h₂
  obtain ⟨g₁, g₂⟩ := vee_projection (k := k)
    (fun l => (hN.lower_pos l).trans_le (hω l).1) (fun l => (hN.lower_pos l).trans_le (hω' l).1)
    (fun l hl => by simp [hl]) (D.ref _ hω')
    (fun i j => (D.le _ hω' i j).trans (h.projection_le i j)) hv
  rw [Function.update_self] at g₁ g₂
  have hωk := hω k
  rcases le_or_gt t (ω k) with hle | hlt
  · exact (g₂ (by rw [h.act]) hle).mono_right (by grind)
  · refine g₁.mono_right ?_
    rw [abs_of_pos (sub_pos.mpr hlt)]
    grind

/-- With the duration `t` of the link `k` that `canRemove` looks at, a wait of `x` for `k` can be
replaced for all durations if it can for that one. -/
private theorem vee_of_withDuration [Fintype V] (D : N.Dists dd) (hN : N.WellFormed)
    (h : M.IsPart N) (hω : N.IsSituation ω) {k : K} {q t : G}
    (ht : t = max (N.lower k) (min (N.upper k) (-q)))
    (hw : (M.withDuration k t).worstDist ks x (N.act k) ≤ ((max q (-t) : G) : WithTop G)) :
    Vee (M.projection ω) x (N.act k) (max q (-ω k)) := by
  obtain ⟨h₁, h₂⟩ := clamp_bounds hN ht
  have hω' := isSituation_update hω h₁ h₂
  exact vee_of_update D hN h hω ht (vee_of_worstDist_le (N := M.withDuration k t)
    ((h.wellFormed hN).withDuration k ((hN.lower_pos k).trans_le h₁))
    ((isSituation_withDuration (h.lower ▸ h₁) (h.upper ▸ h₂)).mpr
      ⟨h.isSituation.mpr hω', by simp⟩) (D.ref _ hω')
    (fun i j => (D.le _ hω' i j).trans (h.projection_le i j)) hw)

omit [IsOrderedAddMonoid G] in
private theorem IsDispatchable.withDuration (h : N.IsDispatchable) {k : K} {t : G}
    (h₁ : N.lower k ≤ t) (h₂ : t ≤ N.upper k) : (N.withDuration k t).IsDispatchable := fun ω hω =>
  h ω ((isSituation_withDuration h₁ h₂).mp hω).1

/-- The test is exact for requirements. -/
private theorem Dists.canRemove_req_iff [Fintype V] [Nontrivial G] {i j : V}
    (D : N.Dists dd) (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) : N.canRemove ks (.inl (i, j)) ↔
      N.IsEquivalent (N.without (.inl (i, j))) ∧ (N.without (.inl (i, j))).IsDispatchable := by
  have hp := isPart_without N (.inl (i, j))
  have low := fun ω hω i j => (D.le ω hω i j).trans (hp.projection_le (ω := ω) i j)
  simp only [canRemove, decide_eq_true_eq]
  constructor
  · intro hw
    refine D.removable (i := i) (j := j) (v := fun _ => N.req i j) hp (fun ω x z hxz => ?_)
      (fun ω => ?_) fun ω hω c hc => vee_of_worstDist_le (hp.wellFormed hN)
        (hp.isSituation.mpr hω) (D.ref ω hω) (low ω hω) (hw.trans hc)
    · refine eq_of_forall_le_iff fun b => ?_
      rw [le_projection_without, le_projection_iff]
      have : (Sum.inl (i, j) : Entry V K) ≠ .inl (x, z) :=
        fun h => hxz (Prod.mk.inj (Sum.inl.inj h.symm))
      simp [this]
    · have := le_projection_without.mp (inf_le_left (b := N.req i j) (a :=
        (N.without (.inl (i, j))).projection ω i j))
      exact le_projection_iff.mpr ⟨inf_le_right, fun k => ⟨(this.2 k).1, fun ha =>
        ⟨((this.2 k).2 ha).1, ((this.2 k).2 ha).2 (by simp)⟩⟩⟩
  · rintro ⟨h₁, h₂⟩
    cases hr : N.req i j with
    | top => exact le_top
    | coe c =>
      exact (h₂.worstDist_le_iff (hp.wellFormed hN) hks).mpr fun ω hω s hs => by
        exact_mod_cast hr ▸ ((h₁.schedules ω (hp.isSituation.mp hω) s).mp hs i j).trans
          (add_le_add_right (projection_le_req i j) _)

/-- The test is exact for waits. -/
private theorem Dists.canRemove_wait_iff [Fintype V] [Nontrivial G] {k : K}
    (D : N.Dists dd) (hN : N.WellFormed)
    (hks : ∀ v, v ∈ ks) : N.canRemove ks (.inr (x, k)) ↔
      N.IsEquivalent (N.without (.inr (x, k))) ∧ (N.without (.inr (x, k))).IsDispatchable := by
  have hp := isPart_without N (.inr (x, k))
  have ne : ∀ ω y z, ¬ (y = x ∧ z = N.act k) →
      (N.without (.inr (x, k))).projection ω y z = N.projection ω y z := fun ω y z hyz => by
    refine eq_of_forall_le_iff fun b => ?_
    rw [le_projection_without, le_projection_iff]
    refine and_congr (by simp) (forall_congr' fun l => and_congr Iff.rfl
      (forall_congr' fun ha => and_congr Iff.rfl ?_))
    have : (Sum.inr (x, k) : Entry V K) ≠ .inr (y, l) := fun h =>
      let ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
      hyz ⟨h₁.symm, h₂ ▸ ha.symm⟩
    simp [this]
  have inf : ∀ ω, (N.without (.inr (x, k))).projection ω x (N.act k) ⊓
      (N.wait x k ⊔ ((-ω k : G) : WithTop G)) ≤ N.projection ω x (N.act k) := fun ω => by
    have := le_projection_without.mp (inf_le_left (b := N.wait x k ⊔ ((-ω k : G) : WithTop G))
      (a := (N.without (.inr (x, k))).projection ω x (N.act k)))
    refine le_projection_iff.mpr ⟨this.1 (by simp), fun l => ⟨(this.2 l).1, fun ha =>
      ⟨((this.2 l).2 ha).1, if hl : k = l then hl ▸ inf_le_right
        else ((this.2 l).2 ha).2 (by simpa using hl)⟩⟩⟩
  have main := D.removable (i := x) (j := N.act k)
    (v := fun ω => N.wait x k ⊔ ((-ω k : G) : WithTop G)) hp ne inf
  cases hq : N.wait x k with
  | top =>
    simp only [canRemove, hq, true_iff]
    exact main fun ω _ c hc => by simp [hq] at hc
  | coe q =>
    simp only [canRemove, hq, decide_eq_true_eq]
    set t := max (N.lower k) (min (N.upper k) (-q)) with ht
    obtain ⟨t₁, t₂⟩ := clamp_bounds hN ht
    refine ⟨fun hw => main fun ω hω c hc =>
        (vee_of_withDuration D hN hp hω ht hw).mono_right (by exact_mod_cast hq ▸ hc),
      fun ⟨h₁, h₂⟩ => ((h₂.withDuration t₁ t₂).worstDist_le_iff ((hp.wellFormed hN).withDuration k
        ((hN.lower_pos k).trans_le t₁)) hks).mpr fun ω hω s hs => ?_⟩
    obtain ⟨hω', hωk⟩ := (isSituation_withDuration (N := N.without (.inr (x, k))) t₁ t₂).mp hω
    exact_mod_cast hq ▸ hωk ▸ ((h₁.schedules ω (hp.isSituation.mp hω') s).mp hs x (N.act k)).trans
      (add_le_add_right (projection_wait x k) _)

/-- **The test is exact.** A dispatchable network can do without an entry if and only if
`canRemove` says so. -/
public theorem IsDispatchable.canRemove_iff [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) :
    N.canRemove ks e ↔ N.IsEquivalent (N.without e) ∧ (N.without e).IsDispatchable := by
  obtain ⟨dd, D, -, -⟩ := h.exists_dists
  rcases e with ⟨i, j⟩ | ⟨x, k⟩
  · exact D.canRemove_req_iff hN hks
  · exact D.canRemove_wait_iff hN hks

/-! ### Removing entries one by one -/

private theorem shrink_spec [Fintype V] [Nontrivial G] (hks : ∀ v, v ∈ ks)
    (es : List (Entry V K)) : ∀ {N : ExtendedSTNU V K G}, N.IsDispatchable → N.WellFormed →
      (shrink ks es N).IsPart N ∧ N.IsEquivalent (shrink ks es N) ∧
        (shrink ks es N).IsDispatchable ∧ ∀ e ∈ es, ∀ M : ExtendedSTNU V K G,
          M.IsPart (shrink ks es N) → (shrink ks es N).IsEquivalent M → M.IsDispatchable →
            M.entries e = ⊤ → (shrink ks es N).entries e = ⊤ := by
  induction es with
  | nil =>
    exact fun h _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩, h, by simp⟩
  | cons e es ih =>
    intro N h hN
    rw [shrink]
    split_ifs with hc
    · obtain ⟨h₁, h₂⟩ := (h.canRemove_iff hN hks).mp hc
      have hp := isPart_without N e
      obtain ⟨g₁, g₂, g₃, g₄⟩ := ih h₂ (hp.wellFormed hN)
      refine ⟨g₁.trans hp, h₁.trans g₂, g₃, fun f hf M => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · intro _ _ _ _
        have : (N.without f).entries f = ⊤ := by
          rcases f with ⟨i, j⟩ | ⟨x, k⟩ <;> simp [entries, without]
        exact (g₁.entries_eq f).elim (·.trans this) id
      · exact g₄ f hf M
    · obtain ⟨g₁, g₂, g₃, g₄⟩ := ih h hN
      refine ⟨g₁, g₂, g₃, fun f hf M m₁ m₂ m₃ m₄ => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · refine absurd ((h.canRemove_iff hN hks).mpr
          (IsPart.between ?_ (isPart_without N f) (g₂.trans m₂) h m₃)) hc
        have hM := m₁.trans g₁
        exact ⟨hM.act, hM.tgt, hM.lower, hM.upper,
          fun i j => if hf : f = .inl (i, j) then .inr (hf ▸ m₄ : M.entries (.inl (i, j)) = ⊤)
            else by simpa [without, hf] using hM.req i j,
          fun x k => if hf : f = .inr (x, k) then .inr (hf ▸ m₄ : M.entries (.inr (x, k)) = ⊤)
            else by simpa [without, hf] using hM.wait x k⟩
      · exact g₄ f hf M m₁ m₂ m₃ m₄

/-- **Going through the entries once is enough.** The result is an equivalent irredundant part.
The list has to contain all requirements and waits of the network. -/
public theorem IsDispatchable.shrink [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) {es : List (Entry V K)}
    (hes : ∀ e, N.entries e ≠ ⊤ → e ∈ es) :
    (shrink ks es N).IsPart N ∧ N.IsEquivalent (shrink ks es N) ∧
      (shrink ks es N).IsIrredundant := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := shrink_spec hks es h hN
  refine ⟨h₁, h₂, h₃.isIrredundant_iff.mpr fun M m₁ m₂ m₃ m₄ => ?_⟩
  have key e (hM : M.entries e = ⊤) : (ExtendedSTNU.shrink ks es N).entries e = ⊤ :=
    if he : N.entries e = ⊤ then (h₁.entries_eq e).elim (·.trans he) id
    else h₄ e (hes e he) M m₁ m₂ m₃ hM
  have hle : (ExtendedSTNU.shrink ks es N).size ≤ M.size := add_le_add
    (Set.encard_le_encard fun p hp => ⟨hp.1, fun hM => hp.2 (key (.inl p) hM)⟩)
    (Set.encard_le_encard fun p hp hM => hp (key (.inr p) hM))
  have hfin : M.size ≠ ⊤ := WithTop.add_ne_top.mpr
    ⟨(Set.toFinite _).encard_lt_top.ne, (Set.toFinite _).encard_lt_top.ne⟩
  exact (ENat.lt_add_one_iff hfin |>.mpr le_rfl).not_ge (m₄ ▸ hle)

/-- **The result has the fewest entries.** If every link can take different durations, and only
links put time-points at a fixed distance, then no equivalent dispatchable network has fewer
requirements and waits. -/
public theorem IsDispatchable.size_shrink_le [Fintype V] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) {es : List (Entry V K)}
    (hes : ∀ e, N.entries e ≠ ⊤ → e ∈ es)
    (hlt : ∀ k, N.lower k < N.upper k) (hfix : N.OnlyLinksFix) (he : N.IsEquivalent M)
    (hM : M.IsDispatchable) : (ExtendedSTNU.shrink ks es N).size ≤ M.size := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact (hfix.size_eq_zero hlt _).trans_le zero_le
  obtain ⟨h₁, h₂, h₃⟩ := h.shrink hN hks hes
  have hl i j : (ExtendedSTNU.shrink ks es N).IsLinked i j ↔ N.IsLinked i j := by
    simp only [STNU.IsLinked, h₁.act, h₁.tgt]
  refine h₃.size_le (h₁.wellFormed hN).toWellFormed (h₁.lower ▸ h₁.upper ▸ hlt)
    (fun ω hω i j hij a => ?_)
    ⟨he.act.trans h₁.act.symm, he.tgt.trans h₁.tgt.symm, he.lower.trans h₁.lower.symm,
      he.upper.trans h₁.upper.symm, fun ω hω s =>
        (he.schedules ω (h₁.isSituation.mp hω) s).trans
          (h₂.schedules ω (h₁.isSituation.mp hω) s).symm⟩
    hM
  obtain ⟨s, hs, hne⟩ := hfix ω (h₁.isSituation.mp hω) i j (fun h => hij ((hl i j).mpr h)) a
  exact ⟨s, (h₂.schedules ω (h₁.isSituation.mp hω) s).mpr hs, hne⟩

end Without

/-! ### Examples -/

section Examples

/-- The activation `2` and the end `3` of a link of duration between `1` and `5`. Time-point `0`
waits `2` for it, and `1` waits `3`. There are deadlines for `1` from `0`, `2` and `3`. -/
@[expose] public def threeDeadlines : ExtendedSTNU (Fin 4) (Fin 1) ℤ where
  req := ![![⊤, 9, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![2, 11, ⊤, ⊤], ![0, 9, ⊤, ⊤]]
  act _ := 2
  tgt _ := 3
  lower _ := 1
  upper _ := 5
  wait := ![![-2], ![-3], ![⊤], ![⊤]]

/-- The conditions of `IsDispatchable.shrink` hold. -/
private example : threeDeadlines.WellFormed ∧ threeDeadlines.IsDispatchable := by
  refine ⟨⟨⟨by decide, by decide, by decide⟩, by decide⟩, fun ω hω => ?_⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ [(1 : ℤ), 2, 3, 4, 5], ω = fun _ => w := by
    obtain ⟨h₁, h₂⟩ := hω 0
    refine ⟨ω 0, ?_, funext fun i => by rw [Subsingleton.elim i 0]⟩
    simp only [threeDeadlines] at h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have key : ∀ w ∈ [(1 : ℤ), 2, 3, 4, 5],
      (∀ u v, threeDeadlines.projection (fun _ => w) u v < 0 →
        (![0, 0, 1, 0] : Fin 4 → ℕ) u < (![0, 0, 1, 0] : Fin 4 → ℕ) v) ∧
      ∀ u v x, 0 ≤ threeDeadlines.projection (fun _ => w) u v →
        threeDeadlines.projection (fun _ => w) v x < 0 →
        threeDeadlines.projection (fun _ => w) u x ≤ threeDeadlines.projection (fun _ => w) u v +
          threeDeadlines.projection (fun _ => w) v x ∨ u = x ∧
            0 ≤ threeDeadlines.projection (fun _ => w) u v +
              threeDeadlines.projection (fun _ => w) v x := by
    decide +kernel
  obtain ⟨h₁, h₂⟩ := key w hw
  refine isDispatchable_iff_hasVeePaths.mpr (hasVeePaths_of_merge h₁ fun u v x c e hc he h₀ h => ?_)
  have := h₂ u v x (hc ▸ by exact_mod_cast h₀) (he ▸ by exact_mod_cast h)
  rw [hc, he] at this
  exact_mod_cast this

/-- Without the deadline from `0`, the other entries still put `1` at most `9` after `0`: if the
link takes at most `2`, by the deadline from its end, and otherwise by the one from its start. -/
private example : (threeDeadlines.without (.inl (0, 1))).worstDist [0, 1, 2, 3] 0 1 = 9 := by
  decide +kernel

/-- **The order matters** if more than links fix distances. If the deadline from `0` is looked at
last of the three, the two others go, and it stays. If it is looked at first, it goes, and they
stay. Each list contains all entries of the network, and the waits stay in both cases. -/
private example :
    let others : List (Entry (Fin 4) (Fin 1)) :=
      [.inl (2, 0), .inl (3, 0), .inr (0, 0), .inr (1, 0)]
    let small := shrink [0, 1, 2, 3]
      ([.inl (2, 1), .inl (3, 1), .inl (0, 1)] ++ others) threeDeadlines
    let large := shrink [0, 1, 2, 3]
      ([.inl (0, 1), .inl (2, 1), .inl (3, 1)] ++ others) threeDeadlines
    small.req = ![![⊤, 9, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![2, ⊤, ⊤, ⊤], ![0, ⊤, ⊤, ⊤]] ∧
    large.req = ![![⊤, ⊤, ⊤, ⊤], ![⊤, ⊤, ⊤, ⊤], ![2, 11, ⊤, ⊤], ![0, 9, ⊤, ⊤]] ∧
    small.wait = threeDeadlines.wait ∧ large.wait = threeDeadlines.wait := by
  decide +kernel

/-- Both waits are needed. -/
private example : ¬ threeDeadlines.canRemove [0, 1, 2, 3] (.inr (0, 0)) ∧
    ¬ threeDeadlines.canRemove [0, 1, 2, 3] (.inr (1, 0)) := by
  decide +kernel

end Examples

end Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
