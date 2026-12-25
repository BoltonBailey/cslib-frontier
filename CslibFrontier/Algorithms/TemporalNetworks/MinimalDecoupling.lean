/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
-- The order on `ℤ` in the examples is found by instance search only.
import Mathlib.Algebra.Order.Group.Int -- shake: keep

/-!
# Minimal temporal decouplings

A temporal decoupling splits a simple temporal network between agents (`Decoupling.lean`). It is
minimal if it cannot be loosened: every decoupling that allows all of its schedules allows no others
([Hunsberger2002Thesis], Definition 5.30). This file describes the minimal decouplings, and shows
that every decoupling lies within one that is found in a single round.

Let `d` be the shortest distances of the network, and `f i` and `g j` those of a decoupling from `i`
to the reference time-point `z` and from `z` to `j`. For `i` and `j` with different owners,
`f i + g j ≤ d i j`. So for given `g` the largest possible `f i` is the minimum of `d i z` and all
`d i j - g j` (`maxToRef`), and in the same way for `g`. `loosen` first raises `f` as far as `g`
allows, then `g` as far as the new `f` allows, and gives each agent its own entries of `d`.

* `loosen` gives a minimal decoupling that allows all schedules of the one it starts from
  (`IsDecoupling.isMinimalDecoupling_loosen`, `IsDecoupling.isFeasiblePotential_loosen`).
* A decoupling is minimal exactly when neither `f` nor `g` can be raised, and each agent's own
  distances are no smaller than `d` and the paths through `z` make them
  (`IsDecoupling.isMinimalDecoupling_iff`).

## Relation to the literature

* [Hunsberger2002Thesis] has another algorithm for the same purpose, Iterative Weakening (Figure
  5.18). It treats each constraint of the decoupling in turn, and removes it or loosens it as far as
  the others allow. Theorem 5.36 says that the result is minimal. That is not true in general: to
  loosen one constraint it can be necessary to add another that the decoupling only implied. The
  proof overlooks this on p. 113, where it says that the constraints other than the loosened one
  entail those of the looser decoupling, apart from one between the same two time-points. The
  examples below have a decoupling that the algorithm does not change and that is not minimal.
  Theorem 5.33 has necessary conditions of another kind.
* [BoerkoelDurfee2013] raises the entries to and from `z` as here, for one time-point after another
  (Algorithm 10), and sketches a proof that the result is minimal (Theorem 12). There a decoupling
  is minimal if no single constraint can be loosened. Apart from redundant constraints this is
  weaker, as the same example shows.
* The characterization, and the proof for a single round of all `f` and then all `g`, are not in the
  cited parts of these sources.
* There may be any number of agents, as in [BoerkoelDurfee2013], and times lie in any linearly
  ordered commutative group, which has to be nontrivial for the characterization.
* A network can have several minimal decouplings, and they differ in how much freedom they leave.
  Decouplings that are best by some measure (Section 5.2.7 of the thesis) are not covered. There is
  no claim about running time.

## Main results

* `Cslib.Algorithms.TemporalNetworks.IsMinimalDecoupling`: minimal decouplings.
* `Cslib.Algorithms.TemporalNetworks.loosen`: one round of loosening.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.isMinimalDecoupling_loosen`: it gives a minimal
  decoupling.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.isMinimalDecoupling_iff`: when a decoupling is
  minimal.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_isMinimalDecoupling`: every decoupling lies
  within a minimal one.

## References

* [Hunsberger, *Group Decision Making and Temporal Reasoning*][Hunsberger2002Thesis]: Section
  5.2.6, Definition 5.30, Theorem 5.33, Figure 5.18 and Theorem 5.36.
* [Boerkoel and Durfee, *Distributed Reasoning for Multiagent Simple Temporal
  Problems*][BoerkoelDurfee2013]: Section 5.2, Algorithm 10 and Theorem 12.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V ι G : Type*}

/-- `C` is a **minimal temporal decoupling** of `D` ([Hunsberger2002Thesis], Definition 5.30, p.
104): a decoupling that allows all schedules of `C` allows no others. The source says this for
constraints that the ones of `C` entail. -/
structure IsMinimalDecoupling [AddCommMonoid G] [LinearOrder G] (z : V)
    (owner : V → ι) (D C : V → V → WithTop G) : Prop
    extends IsDecoupling z owner D C where
  /-- A decoupling with all schedules of `C` has no others. -/
  isFeasiblePotential_of_le : ∀ C₂, IsDecoupling z owner D C₂ →
    (∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph C₂).IsFeasiblePotential (fun _ => True) s) →
    ∀ s, (distanceGraph C₂).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph C).IsFeasiblePotential (fun _ => True) s

variable [AddCommGroup G] [LinearOrder G] {z : V} {owner : V → ι}
  {D C c d : V → V → WithTop G}

section

variable [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- The largest entry from `i` to `z` that goes with the entries `g` from `z`: at most the distance
`d i z`, and at most `d i j - g j` for each `j` with another owner. With `d` transposed it is the
largest entry from `z` to `i` that goes with the entries `g` to `z`.

This is for `g` that some entry goes with: if `g j = ⊤`, then `d i j = ⊤`. Otherwise `d i j - g j`
is `⊤`, and `j` is ignored. -/
@[expose] def maxToRef (z : V) (owner : V → ι) (d : V → V → WithTop G) (g : V → WithTop G) (i : V) :
    WithTop G :=
  min (d i z) (Finset.univ.inf fun j => if IsLocalPair z owner i j then ⊤ else d i j - g j)

/-- **One round of loosening** a decoupling with the shortest distances `c`, in a network with the
shortest distances `d`: the entries to `z` are raised as far as those from `z` allow, then the
entries from `z` as far as the new ones to `z` allow. Each agent keeps its own entries of `d`. -/
@[expose] def loosen (z : V) (owner : V → ι) (d c : V → V → WithTop G) (i j : V) : WithTop G :=
  let f := maxToRef z owner d fun j => c z j
  let g := maxToRef z owner (fun i j => d j i) f
  if i = z then g j else if j = z then f i else if owner i = owner j then d i j else ⊤

omit [Fintype V] [DecidableEq V] [DecidableEq ι] [AddCommGroup G] [LinearOrder G] in
private theorem isLocalPair_comm {i j : V} : IsLocalPair z owner i j ↔ IsLocalPair z owner j i := by
  simp only [IsLocalPair, eq_comm (a := owner i)]; tauto

variable [IsOrderedAddMonoid G]

private theorem le_sub_iff_of {a x y : WithTop G} (h : y = ⊤ → x = ⊤) :
    a ≤ x - y ↔ a + y ≤ x := by
  by_cases hy : y = ⊤
  · simp [hy, h hy]
  · rw [← add_le_add_iff_left_of_ne_top hy, sub_eq_add_neg,
      LinearOrderedAddCommGroupWithTop.neg_add_cancel_right_of_ne_top hy]

private theorem le_maxToRef_iff {g : V → WithTop G} {i : V}
    (hg : ∀ j, ¬ IsLocalPair z owner i j → g j = ⊤ → d i j = ⊤) {a : WithTop G} :
    a ≤ maxToRef z owner d g i ↔
      a ≤ d i z ∧ ∀ j, ¬ IsLocalPair z owner i j → a + g j ≤ d i j := by
  simp only [maxToRef, le_min_iff, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases h : IsLocalPair z owner i j
  · simp [h]
  · simp only [h, ite_false, not_false_iff, true_imp_iff]
    exact le_sub_iff_of (hg j h)

/-- `u` holds the largest entries to `z` that go with the entries `v` from `z`. -/
private def IsMaxTo (z : V) (owner : V → ι) (d : V → V → WithTop G) (v u : V → WithTop G) : Prop :=
  ∀ i a, a ≤ u i ↔ a ≤ d i z ∧ ∀ j, ¬ IsLocalPair z owner i j → a + v j ≤ d i j

omit [Fintype V] [DecidableEq V] [DecidableEq ι] [IsOrderedAddMonoid G] in
private theorem IsMaxTo.apply_ref {u v : V → WithTop G} (hu : IsMaxTo z owner d v u)
    (hd : IsDistanceMatrix d) : u z = 0 :=
  le_antisymm (((hu z _).mp le_rfl).1.trans_eq (hd.self z))
    ((hu z _).mpr ⟨(hd.self z).ge, fun _ hj => absurd (.inl rfl) hj⟩)

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
/-- The largest entries satisfy the triangle inequality. -/
private theorem IsMaxTo.le_add {u v : V → WithTop G} (hu : IsMaxTo z owner d v u)
    (hd : IsDistanceMatrix d) (hv : ∀ k, v k ≤ d z k) (h0 : ∀ k, 0 ≤ u k + v k) (i k : V) :
    u i ≤ d i k + u k := by
  by_cases hl : IsLocalPair z owner i k
  · by_cases hi : i = z
    · subst hi
      rw [hu.apply_ref hd, add_comm]
      exact (h0 k).trans (add_le_add_right (hv k) _)
    cases hw : d i k with
    | top => simp
    | coe w =>
      have key : ∀ {x y : WithTop G}, x + ((-w : G) : WithTop G) ≤ y ↔ x ≤ w + y := fun {x y} => by
        rw [← add_le_add_iff_left_of_ne_top (WithTop.coe_ne_top (a := w)),
          WithTop.LinearOrderedAddCommGroup.coe_neg,
          LinearOrderedAddCommGroupWithTop.neg_add_cancel_right_of_ne_top WithTop.coe_ne_top,
          add_comm y]
      refine key.mp ((hu k _).mpr ⟨key.mpr ?_, fun j hj => ?_⟩)
      · exact ((hu i _).mp le_rfl).1.trans ((hd.tri i z k).trans_eq (by rw [hw]))
      · rw [add_right_comm]
        refine key.mpr ((((hu i _).mp le_rfl).2 j fun h => hj ?_).trans
          ((hd.tri i j k).trans_eq (by rw [hw])))
        by_cases hk : k = z
        · exact .inl hk
        · rcases h with h | h | h
          · exact absurd h hi
          · exact .inr (.inl h)
          · exact .inr (.inr (((hl.resolve_left hi).resolve_left hk).symm.trans h))
  · calc u i ≤ u i + (u k + v k) := le_add_of_nonneg_right (h0 k)
      _ = (u i + v k) + u k := by ac_rfl
      _ ≤ d i k + u k := add_le_add_left (((hu i _).mp le_rfl).2 k hl) _

/-- The distances of the loosened network. -/
private def newDist (d : V → V → WithTop G) (f g : V → WithTop G) (i j : V) : WithTop G :=
  min (d i j) (f i + g j)

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
private theorem isDistanceMatrix_newDist {f g : V → WithTop G} (hd : IsDistanceMatrix d)
    (h0 : ∀ k, 0 ≤ f k + g k) (hf : ∀ i k, f i ≤ d i k + f k) (hg : ∀ k j, g j ≤ g k + d k j) :
    IsDistanceMatrix (newDist d f g) := by
  refine ⟨fun i => ?_, fun i j k => ?_⟩
  · simp [newDist, hd.self, h0]
  · unfold newDist
    rcases min_choice (d i k) (f i + g k) with e₁ | e₁ <;>
      rcases min_choice (d k j) (f k + g j) with e₂ | e₂ <;> rw [e₁, e₂]
    · exact (min_le_left _ _).trans (hd.tri i j k)
    · rw [← add_assoc]
      exact (min_le_right _ _).trans (add_le_add_left (hf i k) _)
    · rw [add_assoc]
      exact (min_le_right _ _).trans (add_le_add_right (hg k j) _)
    · calc min (d i j) (f i + g j) ≤ f i + g j := min_le_right _ _
        _ ≤ f i + g j + (f k + g k) := le_add_of_nonneg_right (h0 k)
        _ = _ := by ac_rfl

omit [Fintype V] [DecidableEq V] [DecidableEq ι] [IsOrderedAddMonoid G] in
private theorem isFeasiblePotential_of_subsingleton [Subsingleton G] (E : V → V → WithTop G)
    (s : V → G) : (distanceGraph E).IsFeasiblePotential (fun _ => True) s :=
  fun _ _ => (Subsingleton.elim _ _).le

variable [Nontrivial G]

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
/-- Decouplings in terms of the shortest distances of both networks. -/
private theorem dist_of_isDecoupling [Finite V] (hd : IsShortestDistanceMatrix D d)
    (hc : IsShortestDistanceMatrix C c) (h : IsDecoupling z owner D C) :
    (∀ i j, c i j ≤ d i j) ∧ ∀ i j, ¬ IsLocalPair z owner i j → c i z + c z j ≤ d i j := by
  classical
  have := Fintype.ofFinite V
  have h' : IsDecoupling z owner d C :=
    { h with isFeasiblePotential := fun s hs =>
      hd.isFeasiblePotential_iff.mp (h.isFeasiblePotential s hs) }
  refine ⟨hc.toIsDistanceMatrix.le_of_forall fun s hs =>
    h'.isFeasiblePotential s (hc.isFeasiblePotential_iff.mpr hs), fun i j hij => ?_⟩
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  obtain ⟨C', hC'⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp h.consistent
  obtain ⟨-, h₂⟩ := (isDecoupling_iff_of_close_eq_inr (fun i => (hd.self i).ge) h.isLocalPair hks
    hC').mp h'
  have := h₂ i j hij
  simp only [IsLocalPair, not_or] at hij
  rwa [hc.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hC'),
    zeroDiag_of_ne _ hij.1, zeroDiag_of_ne _ (Ne.symm hij.2.1)]

section Loosen

/-- The entries to `z` after loosening. -/
local notation "f₁" => maxToRef z owner d (c z)

/-- The entries from `z` after loosening. -/
local notation "g₁" => maxToRef z owner (fun i j => d j i) (maxToRef z owner d (c z))

variable (hd : IsShortestDistanceMatrix D d) (hc : IsShortestDistanceMatrix C c)
  (h : IsDecoupling z owner D C)
include hd hc h

private theorem isMaxTo_f : IsMaxTo z owner d (c z) f₁ := fun i _ =>
  le_maxToRef_iff fun j hj hg => top_le_iff.mp <| by
    simpa [hg] using (dist_of_isDecoupling hd hc h).2 i j hj

private theorem le_f (i : V) : c i z ≤ f₁ i :=
  (isMaxTo_f hd hc h i _).mpr ⟨(dist_of_isDecoupling hd hc h).1 i z,
    (dist_of_isDecoupling hd hc h).2 i⟩

private theorem isMaxTo_g : IsMaxTo z owner (fun i j => d j i) f₁ g₁ := fun j _ =>
  le_maxToRef_iff fun i hi hf => top_le_iff.mp <| by
    have h₁ := ((isMaxTo_f hd hc h i _).mp le_rfl).2 j (isLocalPair_comm.not.mp hi)
    rwa [hf, top_add] at h₁

private theorem le_g (j : V) : c z j ≤ g₁ j :=
  (isMaxTo_g hd hc h j _).mpr ⟨(dist_of_isDecoupling hd hc h).1 z j, fun i hi => by
    rw [add_comm]
    exact ((isMaxTo_f hd hc h i _).mp le_rfl).2 j (isLocalPair_comm.not.mp hi)⟩

private theorem isDistanceMatrix_new : IsDistanceMatrix (newDist d f₁ g₁) := by
  have h0 : ∀ k, 0 ≤ f₁ k + c z k := fun k =>
    ((hc.self k).ge.trans (hc.tri k k z)).trans (add_le_add_left (le_f hd hc h k) _)
  have h0' := fun k => (h0 k).trans (add_le_add_right (le_g hd hc h k) _)
  refine isDistanceMatrix_newDist hd.toIsDistanceMatrix h0'
    ((isMaxTo_f hd hc h).le_add hd.toIsDistanceMatrix ((dist_of_isDecoupling hd hc h).1 z) h0)
    fun k j => ?_
  rw [add_comm]
  exact (isMaxTo_g hd hc h).le_add hd.toIsDistanceMatrix.flip
    (fun k => ((isMaxTo_f hd hc h k _).mp le_rfl).1) (fun k => (h0' k).trans_eq (add_comm _ _)) j k

/-- The loosened network has the schedules of the new distances. -/
private theorem isFeasiblePotential_loosen_iff {s : V → G} :
    (distanceGraph (loosen z owner d c)).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph (newDist d f₁ g₁)).IsFeasiblePotential (fun _ => True) s := by
  have hf := (isMaxTo_f hd hc h).apply_ref hd.toIsDistanceMatrix
  have hg := (isMaxTo_g hd hc h).apply_ref hd.toIsDistanceMatrix.flip
  have hfd := fun i => ((isMaxTo_f hd hc h i _).mp le_rfl).1
  have hgd := fun j => ((isMaxTo_g hd hc h j _).mp le_rfl).1
  simp only [isFeasiblePotential_distanceGraph_iff]
  constructor <;> intro hs i j
  · have hz : ∀ j, (s j : WithTop G) ≤ s z + g₁ j := fun j => by simpa [loosen] using hs z j
    have hz' : ∀ i, (s z : WithTop G) ≤ s i + f₁ i := fun i => by
      by_cases hi : i = z
      · simp [hi, hf]
      · simpa [loosen, hi] using hs i z
    have hsum : (s j : WithTop G) ≤ s i + (f₁ i + g₁ j) := by
      rw [← add_assoc]; exact (hz j).trans (add_le_add_left (hz' i) _)
    rw [newDist, ← min_add_add_left]
    refine le_min ?_ hsum
    by_cases hl : IsLocalPair z owner i j
    · by_cases hi : i = z
      · exact hi ▸ (hz j).trans (add_le_add_right (hgd j) _)
      by_cases hj : j = z
      · exact hj ▸ (hz' i).trans (add_le_add_right (hfd i) _)
      simpa [loosen, hi, hj, (hl.resolve_left hi).resolve_left hj] using hs i j
    · refine hsum.trans (add_le_add_right ?_ _)
      rw [add_comm]
      exact ((isMaxTo_g hd hc h j _).mp le_rfl).2 i (isLocalPair_comm.not.mp hl)
  · refine (hs i j).trans (add_le_add_right ?_ _)
    unfold loosen newDist
    dsimp only
    split_ifs with h₁ h₂
    · subst h₁; simp [hf]
    · subst h₂; simp [hg]
    · exact min_le_left _ _
    · exact le_top

omit [Nontrivial G] in
/-- **Every schedule of `C` is a schedule of the loosened network.** -/
theorem IsDecoupling.isFeasiblePotential_loosen {s : V → G}
    (hs : (distanceGraph C).IsFeasiblePotential (fun _ => True) s) :
    (distanceGraph (loosen z owner d c)).IsFeasiblePotential (fun _ => True) s := by
  cases subsingleton_or_nontrivial G
  · exact isFeasiblePotential_of_subsingleton _ _
  rw [hc.isFeasiblePotential_iff, isFeasiblePotential_distanceGraph_iff] at hs
  refine isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
    (hs i j).trans (add_le_add_right ?_ _)
  unfold loosen
  dsimp only
  split_ifs with h₁ h₂
  · subst h₁; exact le_g hd hc h j
  · subst h₂; exact le_f hd hc h i
  · exact (dist_of_isDecoupling hd hc h).1 i j
  · exact le_top

omit [Nontrivial G] in
/-- **Loosening once gives a minimal decoupling.** [Hunsberger2002Thesis], Theorem 5.36 (p. 109),
and [BoerkoelDurfee2013], Theorem 12 (p. 138), say this of other algorithms; see the module
documentation. -/
theorem IsDecoupling.isMinimalDecoupling_loosen :
    IsMinimalDecoupling z owner D (loosen z owner d c) := by
  have hl : ∀ i j, loosen z owner d c i j ≠ ⊤ → IsLocalPair z owner i j := fun i j hij => by
    by_contra hl
    simp only [IsLocalPair, not_or] at hl
    simp [loosen, hl] at hij
  cases subsingleton_or_nontrivial G
  · exact ⟨⟨hl, ⟨0, isFeasiblePotential_of_subsingleton _ _⟩,
      fun s _ => isFeasiblePotential_of_subsingleton _ _⟩,
      fun _ _ _ _ _ => isFeasiblePotential_of_subsingleton _ _⟩
  have hiff := fun s => isFeasiblePotential_loosen_iff hd hc h (s := s)
  refine ⟨⟨hl, h.consistent.imp fun s => h.isFeasiblePotential_loosen hd hc,
    fun s hs => hd.isFeasiblePotential_iff.mpr ?_⟩, fun C₂ h₂ hle s hs => ?_⟩
  · rw [hiff, isFeasiblePotential_distanceGraph_iff] at hs
    exact isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (hs i j).trans (add_le_add_right (min_le_left _ _) _)
  · obtain ⟨c₂, hc₂⟩ := exists_isShortestDistanceMatrix_iff.mpr h₂.consistent
    obtain ⟨h₃, h₄⟩ := dist_of_isDecoupling hd hc₂ h₂
    have hcc : ∀ i j, c i j ≤ c₂ i j := hc.toIsDistanceMatrix.le_of_forall fun s hs =>
      hc₂.isFeasiblePotential_iff.mp (hle s (h.isFeasiblePotential_loosen hd hc
        (hc.isFeasiblePotential_iff.mpr hs)))
    have hnew := (isDistanceMatrix_new hd hc h).le_of_forall fun s hs =>
      hc₂.isFeasiblePotential_iff.mp (hle s ((hiff s).mpr hs))
    have hfc : ∀ i, f₁ i ≤ c₂ i z := fun i => by
      refine le_trans (le_min ((isMaxTo_f hd hc h i _).mp le_rfl).1 ?_) (hnew i z)
      rw [(isMaxTo_g hd hc h).apply_ref hd.toIsDistanceMatrix.flip, add_zero]
    rw [hc₂.isFeasiblePotential_iff, isFeasiblePotential_distanceGraph_iff] at hs
    refine (hiff s).mpr (isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (hs i j).trans (add_le_add_right (le_min (h₃ i j) ((hc₂.tri i j z).trans (add_le_add
        ((isMaxTo_f hd hc h i _).mpr ⟨h₃ i z, fun k hk =>
          (add_le_add_right (hcc z k) _).trans (h₄ i k hk)⟩)
        ((isMaxTo_g hd hc h j _).mpr ⟨h₃ z j, fun k hk => ?_⟩)))) _))
    rw [add_comm]
    exact (add_le_add_left (hfc k) _).trans (h₄ k j (isLocalPair_comm.not.mp hk))

/-- **When a decoupling is minimal**, in terms of its shortest distances `c` and those of the
network, `d`: the distances to `z` are as large as those from `z` allow, the distances from `z` are
as large as those to `z` allow, and each agent's own distances are those of the network, unless the
way through `z` is shorter. The trivial group has to be excluded, because there an entry `⊤` allows
no more than an entry `0`. -/
theorem IsDecoupling.isMinimalDecoupling_iff : IsMinimalDecoupling z owner D C ↔
    (∀ i, c i z = maxToRef z owner d (c z) i) ∧
      (∀ j, c z j = maxToRef z owner (fun i j => d j i) (fun i => c i z) j) ∧
        ∀ i j, owner i = owner j → c i j = min (d i j) (c i z + c z j) := by
  have hmin := h.isMinimalDecoupling_loosen hd hc
  have hiff := fun s => isFeasiblePotential_loosen_iff hd hc h (s := s)
  constructor
  · intro hC
    have he : ∀ i j, c i j = newDist d f₁ g₁ i j := fun i j => le_antisymm
      (hc.toIsDistanceMatrix.le_of_forall (fun s hs => (hiff s).mp
        (h.isFeasiblePotential_loosen hd hc (hc.isFeasiblePotential_iff.mpr hs))) i j)
      ((isDistanceMatrix_new hd hc h).le_of_forall (fun s hs => hc.isFeasiblePotential_iff.mp
        (hC.isFeasiblePotential_of_le _ hmin.toIsDecoupling
          (fun s => h.isFeasiblePotential_loosen hd hc) s ((hiff s).mpr hs))) i j)
    have h₁ : ∀ i, c i z = f₁ i := fun i => by
      rw [he, newDist, (isMaxTo_g hd hc h).apply_ref hd.toIsDistanceMatrix.flip, add_zero]
      exact min_eq_right ((isMaxTo_f hd hc h i _).mp le_rfl).1
    have h₂ : ∀ j, c z j = g₁ j := fun j => by
      rw [he, newDist, (isMaxTo_f hd hc h).apply_ref hd.toIsDistanceMatrix, zero_add]
      exact min_eq_right ((isMaxTo_g hd hc h j _).mp le_rfl).1
    exact ⟨h₁, fun j => (h₂ j).trans (by rw [← funext h₁]), fun i j _ => by
      rw [h₁ i, h₂ j]; exact he i j⟩
  · rintro ⟨h₁, h₂, h₃⟩
    rw [funext h₁] at h₂
    have hle : ∀ i j, newDist d f₁ g₁ i j ≤ C i j := fun i j => by
      by_cases hl : C i j = ⊤
      · simp [hl]
      refine le_trans ?_ (hc.le i j)
      rw [newDist, ← h₁, ← h₂]
      rcases h.isLocalPair i j hl with rfl | rfl | ho
      · simp [hc.self]
      · simp [hc.self]
      · exact (h₃ i j ho).ge
    have key : ∀ s, (distanceGraph (loosen z owner d c)).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph C).IsFeasiblePotential (fun _ => True) s := fun s hs =>
      isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
        (isFeasiblePotential_distanceGraph_iff.mp ((hiff s).mp hs) i j).trans
          (add_le_add_right (hle i j) _)
    exact ⟨h, fun C₂ h₂ hle s hs =>
      key s (hmin.isFeasiblePotential_of_le C₂ h₂ (fun s hs => hle s (key s hs)) s hs)⟩

end Loosen

end

/-- **Every decoupling lies within a minimal one.** -/
theorem IsDecoupling.exists_isMinimalDecoupling [IsOrderedAddMonoid G] [Finite V]
    (h : IsDecoupling z owner D C) :
    ∃ C₂, IsMinimalDecoupling z owner D C₂ ∧
      ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph C₂).IsFeasiblePotential (fun _ => True) s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := exists_isShortestDistanceMatrix_iff.mpr h.consistent
  obtain ⟨d, hd⟩ := exists_isShortestDistanceMatrix_iff.mpr (h.consistent.imp h.isFeasiblePotential)
  exact ⟨_, h.isMinimalDecoupling_loosen hd hc, fun s => h.isFeasiblePotential_loosen hd hc⟩

/-! ### Examples

Agent `false` owns time-point `1`, agent `true` owns `2` and `3`, and `0` is the reference
time-point. The decoupling `split a b` has the entries `a` from `1` to `0` and `b` from `0` to `2`,
and the entries of the network that belong to agent `true`. -/

private def net : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, ⊤, 4, ⊤], ![⊤, ⊤, 7, 12], ![⊤, ⊤, ⊤, 6],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), ⊤]]

private def netOwner : Fin 4 → Bool := ![false, false, true, true]

private def split (a b : ℤ) : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, ⊤, (b : WithTop ℤ), ⊤], ![(a : WithTop ℤ), 0, ⊤, ⊤], ![⊤, ⊤, 0, 6],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), 0]]

private def splitDist : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, ⊤, 3, 9], ![3, 0, 6, 12], ![4, ⊤, 0, 6],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), 0]]

private theorem close_split : close (split 3 3) [0, 1, 2, 3] = .inr splitDist :=
  Sum.getRight?_eq_some_iff.mp (by decide +kernel)

private theorem isDecoupling_split : IsDecoupling 0 netOwner net (split 3 3) :=
  (isDecoupling_iff_of_close_eq_inr (by decide) (by decide) (by decide) close_split).mpr
    (by decide +kernel)

/-! Neither of the two entries can be raised. -/

private example : ¬ IsDecoupling 0 netOwner net (split 4 3) := fun h => by
  have := h.isFeasiblePotential ![0, -4, 3, 9]
    (isFeasiblePotential_distanceGraph_iff.mpr (by decide))
  exact absurd (isFeasiblePotential_distanceGraph_iff.mp this) (by decide)

private example : ¬ IsDecoupling 0 netOwner net (split 3 4) := fun h => by
  have := h.isFeasiblePotential ![0, -3, 4, 10]
    (isFeasiblePotential_distanceGraph_iff.mpr (by decide))
  exact absurd (isFeasiblePotential_distanceGraph_iff.mp this) (by decide)

/-! But `split 3 3` is not minimal. Its entries `3` from `0` to `2` and `6` from `2` to `3` imply
`9` from `0` to `3`. With that entry added, the one from `0` to `2` can be `4`.

Iterative Weakening does not change `split 3 3`, in either order. It always keeps the distances of
the network between time-points of one agent and `0` (Definition 5.31), here also `10` from `1` to
`0`, `4` from `0` to `2` and `10` from `0` to `3`. So it only treats the two entries `3`.

* Without the entry from `1` to `0`, that distance is `10`, and neither `7` nor `12` holds. The new
  bound is the minimum of `7 - 3` and `12 - 9`, which is `3`.
* Without the entry from `0` to `2`, the distances from `0` to `2` and `3` are `4` and `10`. Then
  `7` holds, since `3 + 4 ≤ 7`, but `12` does not. The new bound is `12 - 3 - 6`, which is `3`.

This is not formalized. -/

private def looser : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, ⊤, 4, 9], ![3, 0, ⊤, ⊤], ![⊤, ⊤, 0, 6],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), 0]]

private theorem isDecoupling_looser : IsDecoupling 0 netOwner net looser := by
  have h : close looser [0, 1, 2, 3] = .inr ![![0, ⊤, 4, 9], ![3, 0, 7, 12], ![4, ⊤, 0, 6],
      ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), 0]] :=
    Sum.getRight?_eq_some_iff.mp (by decide +kernel)
  exact (isDecoupling_iff_of_close_eq_inr (by decide) (by decide) (by decide) h).mpr
    (by decide +kernel)

private example : IsDecoupling 0 netOwner net (split 3 3) ∧
    ¬ IsMinimalDecoupling 0 netOwner net (split 3 3) := by
  refine ⟨isDecoupling_split, fun h => ?_⟩
  have := h.isFeasiblePotential_of_le looser isDecoupling_looser (fun s hs => by
      rw [← isFeasiblePotential_iff_of_close_eq_inr close_split,
        isFeasiblePotential_distanceGraph_iff] at hs
      have hle : ∀ i j, splitDist i j ≤ looser i j := by decide
      exact isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
        (hs i j).trans (add_le_add_right (hle i j) _)) ![0, -3, 4, 9]
    (isFeasiblePotential_distanceGraph_iff.mpr (by decide))
  exact absurd (isFeasiblePotential_distanceGraph_iff.mp this) (by decide)

/-! Loosening finds `looser`, with the entry `4` from `2` to `0` that `6` and `-2` imply. -/

private def netDist : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, ⊤, 4, 10], ![10, 0, 7, 12], ![4, ⊤, 0, 6],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ((-3 : ℤ) : WithTop ℤ), 0]]

private example : close net [0, 1, 2, 3] = .inr fun i j => if i = j then ![8, ⊤, 3, 3] i else
    netDist i j :=
  Sum.getRight?_eq_some_iff.mp (by decide +kernel)

private example : ∀ i j, loosen 0 netOwner netDist splitDist i j =
    if (i, j) = (2, 0) then 4 else looser i j := by
  decide +kernel

/-! A network whose only constraint is `t 2 ≤ t 1` has several minimal decouplings: `t 1` is at
least `-a` and `t 2` at most `-a` after `0`, for example for `a = 0` and `a = 1`. -/

private def before : Fin 3 → Fin 3 → WithTop ℤ := ![![0, ⊤, ⊤], ![⊤, 0, 0], ![⊤, ⊤, 0]]

private def cut (a b : ℤ) : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![0, ⊤, (b : WithTop ℤ)], ![(a : WithTop ℤ), 0, ⊤], ![⊤, ⊤, 0]]

private def cutDist (a b : ℤ) : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![0, ⊤, (b : WithTop ℤ)], ![(a : WithTop ℤ), 0, 0], ![⊤, ⊤, 0]]

private theorem isMinimalDecoupling_cut {a b : ℤ} (h : (a, b) = (0, 0) ∨ (a, b) = (1, -1)) :
    IsMinimalDecoupling 0 ![false, false, true] before (cut a b) := by
  have hd : close before [0, 1, 2] = .inr before := Sum.getRight?_eq_some_iff.mp (by decide +kernel)
  have hks : ∀ v : Fin 3, v ∈ [0, 1, 2] := by decide
  rcases h with h | h <;> cases h
  · have hc : close (cut 0 0) [0, 1, 2] = .inr (cutDist 0 0) :=
      Sum.getRight?_eq_some_iff.mp (by decide +kernel)
    exact (((isDecoupling_iff_of_close_eq_inr (by decide) (by decide) hks hc).mpr
      (by decide +kernel)).isMinimalDecoupling_iff
        (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hd)
        (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hc)).mpr (by decide +kernel)
  · have hc : close (cut 1 (-1)) [0, 1, 2] = .inr (cutDist 1 (-1)) :=
      Sum.getRight?_eq_some_iff.mp (by decide +kernel)
    exact (((isDecoupling_iff_of_close_eq_inr (by decide) (by decide) hks hc).mpr
      (by decide +kernel)).isMinimalDecoupling_iff
        (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hd)
        (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hc)).mpr (by decide +kernel)

private example : IsMinimalDecoupling 0 ![false, false, true] before (cut 0 0) ∧
    IsMinimalDecoupling 0 ![false, false, true] before (cut 1 (-1)) ∧
    (distanceGraph (cut 0 0)).IsFeasiblePotential (fun _ => True) ![0, 0, 0] ∧
    ¬ (distanceGraph (cut 1 (-1))).IsFeasiblePotential (fun _ => True) ![0, 0, 0] :=
  ⟨isMinimalDecoupling_cut (.inl rfl), isMinimalDecoupling_cut (.inr rfl),
    isFeasiblePotential_distanceGraph_iff.mpr (by decide),
    isFeasiblePotential_distanceGraph_iff.not.mpr (by decide)⟩

/-! In the trivial group, the network with no constraints is a minimal decoupling of one with the
entry `0` everywhere. But its entry from `1` to `0` is not the largest one that the distances of the
other network allow. -/

private example [IsOrderedAddMonoid G] [Subsingleton G] :
    let C : Fin 2 → Fin 2 → WithTop G := fun i j => if i = j then 0 else ⊤
    IsMinimalDecoupling 0 id (fun _ _ => 0) C ∧
      C 1 0 ≠ maxToRef 0 id (fun _ _ => 0) (C 0) 1 := by
  refine ⟨⟨⟨fun i j _ => ?_, ⟨0, isFeasiblePotential_of_subsingleton _ _⟩,
    fun s _ => isFeasiblePotential_of_subsingleton _ _⟩,
    fun _ _ _ _ _ => isFeasiblePotential_of_subsingleton _ _⟩, ?_⟩
  · revert i j; simp [IsLocalPair]
  · exact ((min_le_left _ _).trans_lt (WithTop.coe_lt_top 0)).ne'

end Cslib.Algorithms.TemporalNetworks
