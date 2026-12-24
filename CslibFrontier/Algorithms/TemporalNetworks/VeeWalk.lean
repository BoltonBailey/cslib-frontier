/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork

/-!
# Vee-paths with weights

A network is dispatchable if any two joined time-points have a vee-path, a shortest path of negative
entries followed by nonnegative ones (`isDispatchable_iff_hasVeePaths`). To compare the vee-paths of
two matrices, this file states them without arcs: a walk in a matrix is given by its ends and its
weight, and the nonnegative half of a vee-path is read backwards, so that both halves can be treated
alike.

## Main definitions

* `VeeWalk.Walk`, `VeeWalk.Vee`: walks and vee-paths, with their weights.
* `VeeWalk.IsRef`: what is needed of distances. They are not tied to one matrix, because the same
  distances are used for several.
* `VeeWalk.HasVees`: every finite distance is reached by a vee-path. If `d` holds the shortest
  distances of `C`, this is `HasVeePaths C`, for walks given by their weights.

## Main results

* `VeeWalk.Vee.cut`: a vee-path that needs an entry can be cut there.
* `VeeWalk.HasVees.of_vee`: an entry can be removed if another vee-path does its work. This is
  modelled on Lemma 3 of [HunsbergerPosenato2024Minimal][HunsbergerPosenato2024Minimal], which
  removes an edge of a dispatchable network. Here one entry of a matrix changes, and the vee-paths
  are for given distances.
* `VeeWalk.HasVees.of_not_hasVees`: otherwise the entry is a shortest path, and the only vee-path.
* `VeeWalk.Vee.transfer`: how much longer a vee-path gets if the negative entries into one
  time-point and the nonnegative ones out of it do.
* `VeeWalk.isDispatchable_of_hasVees`, `VeeWalk.exists_ref`: the connection with dispatchability.

## References

* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal], Lemma 3 (background).
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.VeeWalk

variable {V G : Type*} [AddCommGroup G] [LinearOrder G]

/-! ### Weighted walks and vee-paths -/

/-- A walk with arcs of one kind, and its weight. -/
inductive Walk (C : V → V → WithTop G) (R : G → Prop) : V → V → G → Prop
  | nil (x : V) : Walk C R x x 0
  | cons {x z y : V} {c w : G} (hc : C x z = c) (hR : R c) (h : Walk C R z y w) :
      Walk C R x y (c + w)

/-- A vee-path of weight at most `w`; the non-negative part is read backwards. -/
@[expose] def Vee (C : V → V → WithTop G) (x y : V) (w : G) : Prop :=
  ∃ z a b, Walk C (· < 0) x z a ∧ Walk (fun i j => C j i) (0 ≤ ·) y z b ∧ a + b ≤ w

/-- What is needed of shortest distances: `0` on the diagonal and the triangle inequality. -/
structure IsRef (d : V → V → WithTop G) : Prop where
  self : ∀ i, d i i = 0
  tri : ∀ i j k, d i j ≤ d i k + d k j

/-- Every finite distance is reached by a vee-path of at most that weight. If the distances are
below `C`, the weight is the same. -/
@[expose] def HasVees (C d : V → V → WithTop G) : Prop := ∀ x y w, d x y = (w : G) → Vee C x y w

variable [IsOrderedAddMonoid G] {C C' d : V → V → WithTop G} {R : G → Prop} {x y z i j : V}
  {a b c w : G}

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Walks can be joined. -/
theorem Walk.append (h₁ : Walk C R x z a) (h₂ : Walk C R z y b) : Walk C R x y (a + b) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hc hR _ ih => rw [add_assoc]; exact .cons hc hR (ih h₂)

omit [IsOrderedAddMonoid G] in
/-- Distances read backwards are distances. -/
private theorem IsRef.flip (hd : IsRef d) : IsRef fun i j => d j i :=
  ⟨hd.self, fun i j k => (hd.tri j i k).trans_eq (add_comm _ _)⟩

/-- The triangle inequality for bounds. -/
theorem IsRef.le_add (hd : IsRef d) (h₁ : d x z ≤ (a : WithTop G))
    (h₂ : d z y ≤ (b : WithTop G)) : d x y ≤ ((a + b : G) : WithTop G) :=
  (hd.tri x y z).trans (by rw [WithTop.coe_add]; exact add_le_add h₁ h₂)

/-- There is no negative way back. -/
theorem IsRef.nonneg_add (hd : IsRef d) (h₁ : d x y ≤ (a : WithTop G))
    (h₂ : d y x ≤ (b : WithTop G)) : 0 ≤ a + b := by
  have := hd.le_add h₁ h₂
  rw [hd.self] at this
  exact_mod_cast this

/-- No walk is shorter than the distance. -/
theorem Walk.le (h : Walk C R x y w) (hd : IsRef d) (hC : ∀ i j, d i j ≤ C i j) :
    d x y ≤ (w : WithTop G) := by
  induction h with
  | nil => simp [hd.self]
  | cons hc _ _ ih => exact hd.le_add ((hC _ _).trans_eq hc) ih

/-- A walk of negative arcs is empty or has negative weight. -/
theorem Walk.neg (h : Walk C (· < 0) x y w) : x = y ∧ w = 0 ∨ w < 0 := by
  induction h with
  | nil => simp
  | cons _ hR _ ih => right; rcases ih with ⟨-, h⟩ | h <;> grind

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- A walk along the reversed arcs, read backwards. -/
theorem Walk.unflip (h : Walk (fun i j => C j i) R y x w) : Walk C R x y w := by
  induction h with
  | nil => exact .nil _
  | cons hc hR _ ih =>
    have := ih.append (.cons hc hR (.nil _))
    rwa [add_zero, add_comm] at this

/-- The differences of the times of a schedule are distances. -/
theorem isRef_sub (s : V → G) : IsRef fun i j => ((s j - s i : G) : WithTop G) where
  self i := by simp
  tri i j k := by exact_mod_cast (by grind : s j - s i ≤ s k - s i + (s j - s k))

/-- A walk of nonnegative arcs has nonnegative weight. -/
theorem Walk.nonneg (h : Walk C (0 ≤ ·) x y w) : 0 ≤ w := by
  induction h with
  | nil => rfl
  | cons _ hR _ ih => exact add_nonneg hR ih

/-- A shortest walk stays a walk if entries get smaller, but not less than the distances. -/
private theorem Walk.mono (h : Walk C R x y w) (hd : IsRef d) (hC : ∀ i j, C' i j ≤ C i j)
    (hC' : ∀ i j, d i j ≤ C' i j) (hw : (w : WithTop G) ≤ d x y) : Walk C' R x y w := by
  induction h with
  | nil => exact .nil _
  | @cons x z y c w hc hR h ih =>
    have h₁ := h.le hd fun i j => (hC' i j).trans (hC i j)
    obtain ⟨v, hv, hvw⟩ := WithTop.le_coe_iff.mp h₁
    obtain ⟨u, hu, huc⟩ := WithTop.le_coe_iff.mp ((hC x z).trans_eq hc)
    have h₂ := hw.trans (hd.le_add ((hC' x z).trans_eq hu) hv.le)
    have h₂ : c + w ≤ u + v := by exact_mod_cast h₂
    obtain rfl : u = c := by grind
    exact .cons hu hR (ih (by rw [hv]; exact_mod_cast (by grind : w ≤ v)))

/-- A walk avoids an arc, or it can be cut at its first and last use of it. -/
private theorem Walk.cut (h : Walk C R x y w) (hc : C i j = c) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) :
    Walk C' R x y w ∨ R c ∧ ∃ a b, Walk C' R x i a ∧ Walk C' R j y b ∧ a + c + b ≤ w := by
  induction h with
  | nil => exact .inl (.nil _)
  | @cons x z y c' w hc' hR h ih =>
    by_cases hxz : x = i ∧ z = j
    · obtain ⟨rfl, rfl⟩ := hxz
      obtain rfl : c = c' := by rw [hc] at hc'; exact_mod_cast hc'
      right
      refine ⟨hR, ?_⟩
      rcases ih with ih | ⟨-, a, b, ha, hb, hab⟩
      · exact ⟨0, w, .nil _, ih, by simp⟩
      · refine ⟨0, b, .nil _, hb, ?_⟩
        have := hd.nonneg_add (ha.le hd hdC') ((hC _ _).trans_eq hc)
        grind
    · rw [← hC' _ _ hxz] at hc'
      rcases ih with ih | ⟨hc₀, a, b, ha, hb, hab⟩
      · exact .inl (.cons hc' hR ih)
      · exact .inr ⟨hc₀, _, b, .cons hc' hR ha, hb, by grind⟩

omit [IsOrderedAddMonoid G] in
/-- The bound on the weight of a vee-path can grow. -/
theorem Vee.mono_right (h : Vee C x y a) (hab : a ≤ b) : Vee C x y b := by
  obtain ⟨z, u, v, h₁, h₂, h₃⟩ := h
  exact ⟨z, u, v, h₁, h₂, h₃.trans hab⟩

omit [IsOrderedAddMonoid G] in
/-- The empty vee-path. -/
theorem Vee.nil (x : V) : Vee C x x 0 := ⟨x, 0, 0, .nil _, .nil _, by simp⟩

/-- A vee-path after a negative arc. -/
theorem Vee.cons (hc : C x z = c) (h0 : c < 0) (h : Vee C z y w) : Vee C x y (c + w) := by
  obtain ⟨m, a, b, ha, hb, hab⟩ := h
  exact ⟨m, c + a, b, .cons hc h0 ha, hb, by
    rw [add_assoc]; exact add_le_add_right hab c⟩

/-- What a vee-path looks like that needs the arc from `i` to `j`. -/
theorem Vee.cut (h : Vee C x y w) (hc : C i j = c) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) :
    Vee C' x y w ∨
      (c < 0 ∧ ∃ z a b b', Walk C' (· < 0) x i a ∧ Walk C' (· < 0) j z b ∧
        Walk (fun i j => C' j i) (0 ≤ ·) y z b' ∧ a + c + b + b' ≤ w) ∨
      (0 ≤ c ∧ ∃ z a a' b, Walk C' (· < 0) x z a ∧ Walk (fun i j => C' j i) (0 ≤ ·) i z a' ∧
        Walk (fun i j => C' j i) (0 ≤ ·) y j b ∧ a + a' + c + b ≤ w) := by
  obtain ⟨z, u, v, h₁, h₂, h₃⟩ := h
  have h₂ := h₂.cut (i := j) (j := i) (C' := fun i j => C' j i) hc hd.flip (fun i j => hC j i)
    (fun x y h => hC' y x fun h' => h ⟨h'.2, h'.1⟩) fun i j => hdC' j i
  rcases h₁.cut hc hd hC hC' hdC' with h₁ | ⟨hc₁, a, b, ha, hb, hab⟩ <;>
    rcases h₂ with h₂ | ⟨hc₂, a', b', ha', hb', hab'⟩
  · exact .inl ⟨z, u, v, h₁, h₂, h₃⟩
  · exact .inr (.inr ⟨hc₂, z, u, b', a', h₁, hb', ha', by grind⟩)
  · exact .inr (.inl ⟨hc₁, z, a, b, v, ha, hb, h₂, by grind⟩)
  · exact absurd hc₁ (not_lt.mpr hc₂)

/-- The same with distances in place of the pieces. -/
theorem Vee.cut_le (h : Vee C x y w) (hc : C i j = c) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) :
    Vee C' x y w ∨ ∃ a b : G, d x i ≤ (a : WithTop G) ∧ d j y ≤ (b : WithTop G) ∧ a + c + b ≤ w ∧
      (c < 0 → a ≤ 0) ∧ (0 ≤ c → 0 ≤ b) := by
  rcases h.cut hc hd hC hC' hdC' with h | ⟨hc₀, z, a, b, b', ha, hb, hb', h⟩ |
    ⟨hc₀, z, a, a', b, ha, ha', hb, h⟩
  · exact .inl h
  · refine .inr ⟨a, b + b', ha.le hd hdC', hd.le_add (hb.le hd hdC')
      (hb'.le hd.flip fun i j => hdC' j i), by grind, fun _ => ?_,
      fun h => absurd hc₀ (not_lt.mpr h)⟩
    rcases ha.neg with h | h <;> grind
  · exact .inr ⟨a + a', b, hd.le_add (ha.le hd hdC') (ha'.le hd.flip fun i j => hdC' j i),
      hb.le hd.flip fun i j => hdC' j i, by grind, fun h => absurd h (not_lt.mpr hc₀),
      fun _ => hb.nonneg⟩

/-- **An arc can go if another vee-path does its work.** -/
theorem HasVees.of_vee (h : HasVees C d) (hc : C i j = c) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j)
    (hv : Vee C' i j c) : HasVees C' d := by
  intro x y w hw
  obtain ⟨m, n, k, hn, hk, hnk⟩ := hv
  have dn := hn.le hd hdC'
  have dk := hk.le hd.flip fun i j => hdC' j i
  rcases (h x y w hw).cut hc hd hC hC' hdC' with h' | ⟨hc₀, z, a, b, b', ha, hb, hb', hle⟩ |
    ⟨hc₀, z, a, a', b, ha, ha', hb, hle⟩
  · exact h'
  · have hk0 := hk.nonneg
    obtain ⟨r, hr, hrle⟩ := WithTop.le_coe_iff.mp (hd.le_add (hd.le_add dk (hb.le hd hdC'))
      (hb'.le hd.flip fun i j => hdC' j i))
    rcases (h m y r hr).cut hc hd hC hC' hdC' with ⟨m', r₁, r₂, h₁, h₂, h₃⟩ |
      ⟨-, -, a', -, -, h₁, -, -, -⟩ | ⟨h₀, -⟩
    · exact ⟨m', _, _, (ha.append hn).append h₁, h₂, by grind⟩
    · have := hd.nonneg_add dn (h₁.le hd hdC')
      rcases h₁.neg with h | h <;> grind
    · exact absurd hc₀ (not_lt.mpr h₀)
  · rcases hn.neg with ⟨rfl, rfl⟩ | hn0
    · exact ⟨z, a, _, ha, (hb.append hk).append ha', by grind⟩
    have dxi := hd.le_add (ha.le hd hdC') (ha'.le hd.flip fun i j => hdC' j i)
    obtain ⟨r, hr, hrle⟩ := WithTop.le_coe_iff.mp (hd.le_add dxi dn)
    rcases (h x m r hr).cut hc hd hC hC' hdC' with ⟨m', r₁, r₂, h₁, h₂, h₃⟩ | ⟨h₀, -⟩ |
      ⟨-, m', p, p', q, h₁, h₂, h₃, h₄⟩
    · exact ⟨m', r₁, _, h₁, (hb.append hk).append h₂, by grind⟩
    · exact absurd h₀ (not_lt.mpr hc₀)
    · have := h₃.nonneg
      have := hd.le_add (hd.le_add (hd.le_add (h₁.le hd hdC')
        (h₂.le hd.flip fun i j => hdC' j i)) ((hC i j).trans_eq hc))
          (hb.le hd.flip fun i j => hdC' j i)
      rw [hw] at this
      have : w ≤ p + p' + c + b := by exact_mod_cast this
      grind

/-- If an arc cannot go, it is a shortest path, and the only vee-path of its weight. -/
theorem HasVees.of_not_hasVees (h : HasVees C d) (hc : C i j = c) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j) (hC' : ∀ x y, ¬ (x = i ∧ y = j) → C' x y = C x y)
    (hdC' : ∀ i j, d i j ≤ C' i j) (hn : ¬ HasVees C' d) : d i j = c ∧ ¬ Vee C' i j c := by
  have hv : ¬ Vee C' i j c := fun hv => hn (h.of_vee hc hd hC hC' hdC' hv)
  refine ⟨?_, hv⟩
  obtain ⟨v, hv', hvc⟩ := WithTop.le_coe_iff.mp ((hC i j).trans_eq hc)
  rcases (h i j v hv').cut_le hc hd hC hC' hdC' with h | ⟨a, b, ha, hb, hab, -⟩
  · exact absurd (h.mono_right hvc) hv
  · rw [hd.self] at ha hb
    have ha : 0 ≤ a := by exact_mod_cast ha
    have hb : 0 ≤ b := by exact_mod_cast hb
    rw [hv', show v = c by grind]

/-- Vee-paths remain if entries get smaller, but not less than the distances. -/
theorem HasVees.mono (h : HasVees C d) (hd : IsRef d) (hC : ∀ i j, C' i j ≤ C i j)
    (hC' : ∀ i j, d i j ≤ C' i j) : HasVees C' d := by
  intro x y w hw
  obtain ⟨z, a, b, ha, hb, hab⟩ := h x y w hw
  have hdC := fun i j => (hC' i j).trans (hC i j)
  have da := ha.le hd hdC
  have db := hb.le hd.flip fun i j => hdC j i
  obtain ⟨u, hu, hua⟩ := WithTop.le_coe_iff.mp da
  obtain ⟨v, hv, hvb⟩ := WithTop.le_coe_iff.mp db
  have := hd.le_add hu.le hv.le
  rw [hw] at this
  have : w ≤ u + v := by exact_mod_cast this
  exact ⟨z, a, b, ha.mono hd hC hC' (by rw [hu]; exact_mod_cast (by grind : a ≤ u)),
    hb.mono (C' := fun i j => C' j i) hd.flip (fun i j => hC j i) (fun i j => hC' j i)
      (by rw [show d z y = v from hv]; exact_mod_cast (by grind : b ≤ v)), hab⟩

/-! ### Changing one duration -/

/-- If arcs into `t` may get longer by `δ`, so may a walk: it can be cut at its last visit. -/
private theorem Walk.transfer {t : V} {δ : G} (hd : IsRef d) (hC : ∀ i j, d i j ≤ C i j)
    (hC' : ∀ x z (c : G), C x z = c → R c → ∃ c' : G, C' x z = c' ∧ R c' ∧
      (c' ≤ c ∨ z = t ∧ c' ≤ c + δ)) (h : Walk C R x y w) :
    (∃ w' ≤ w, Walk C' R x y w') ∨ (∃ w' ≤ w + δ, Walk C' R x y w') ∧
      ∃ p w' : G, Walk C' R t y w' ∧ d x t ≤ (p : WithTop G) ∧ p + w' ≤ w := by
  induction h with
  | nil => exact .inl ⟨0, le_rfl, .nil _⟩
  | @cons x z y c w hc hR h ih =>
    obtain ⟨c', hc', hR', hcc⟩ := hC' x z c hc hR
    have dxz := (hC x z).trans_eq hc
    rcases ih with ⟨w', hw', h'⟩ | ⟨⟨w', hw', h'⟩, p, w₂, h₂, hp, hpw⟩
    · rcases hcc with hcc | ⟨rfl, hcc⟩
      · exact .inl ⟨_, add_le_add hcc hw', .cons hc' hR' h'⟩
      · exact .inr ⟨⟨_, by grind, .cons hc' hR' h'⟩, c, w', h', dxz, by grind⟩
    · refine .inr ⟨?_, c + p, w₂, h₂, hd.le_add dxz hp, by grind⟩
      rcases hcc with hcc | ⟨rfl, hcc⟩
      · exact ⟨_, by grind, .cons hc' hR' h'⟩
      · rw [hd.self] at hp
        have hp : 0 ≤ p := by exact_mod_cast hp
        exact ⟨_, by grind, .cons hc' hR' h₂⟩

/-- How much longer a vee-path gets if negative arcs into `t` do, by at most `δ₁`, and nonnegative
arcs out of `t`, by at most `δ₂`. -/
theorem Vee.transfer {t : V} {δ₁ δ₂ : G} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hd : IsRef d)
    (hC : ∀ i j, d i j ≤ C i j)
    (hneg : ∀ x z (c : G), C x z = c → c < 0 → ∃ c' : G, C' x z = c' ∧ c' < 0 ∧
      (c' ≤ c ∨ z = t ∧ c' ≤ c + δ₁))
    (hnn : ∀ x z (c : G), C z x = c → 0 ≤ c → ∃ c' : G, C' z x = c' ∧ 0 ≤ c' ∧
      (c' ≤ c ∨ z = t ∧ c' ≤ c + δ₂)) (h : Vee C x y w) :
    Vee C' x y (w + δ₁ + δ₂) ∧ (y = t → Vee C' x y (w + δ₁)) := by
  obtain ⟨z, a, b, ha, hb, hab⟩ := h
  obtain ⟨a', ha', h₃⟩ : ∃ a' ≤ a + δ₁, Walk C' (· < 0) x z a' := by
    rcases ha.transfer hd hC hneg with ⟨a', h, h'⟩ | ⟨⟨a', h, h'⟩, -⟩
    · exact ⟨a', by grind, h'⟩
    · exact ⟨a', h, h'⟩
  rcases hb.transfer (C' := fun i j => C' j i) hd.flip (fun i j => hC j i) hnn with
    ⟨b', h, h'⟩ | ⟨⟨b', h, h'⟩, p, b₂, h₄, hp, hpb⟩
  · exact ⟨⟨z, a', b', h₃, h', by grind⟩, fun _ => ⟨z, a', b', h₃, h', by grind⟩⟩
  · refine ⟨⟨z, a', b', h₃, h', by grind⟩, ?_⟩
    rintro rfl
    rw [hd.self] at hp
    have hp : 0 ≤ p := by exact_mod_cast hp
    exact ⟨z, a', b₂, h₃, h₄, by grind⟩

/-! ### Dispatchable networks -/

section Dispatchable
open ShortestPaths
variable {D : V → V → WithTop G}

omit [IsOrderedAddMonoid G] [LinearOrder G] in
/-- A walk with weights as a list of arcs. -/
private theorem Walk.exists_arcs (h : Walk D R x y w) :
    ∃ p, (distanceGraph D).IsWalk (fun _ => True) x y p ∧
    (∀ a ∈ p, R ((distanceGraph D).weight a)) ∧ (distanceGraph D).walkWeight p = w := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons x z y c w hc hR _ ih =>
    obtain ⟨p, h₁, h₂, h₃⟩ := ih
    let a : {e : V × V // D e.1 e.2 ≠ ⊤} := ⟨(x, z), by simp [hc]⟩
    have ha : (distanceGraph D).weight a = c :=
      WithTop.coe_injective ((coe_distanceGraph_weight D a).trans hc)
    exact ⟨a :: p, ⟨rfl, trivial, h₁⟩, by simpa [ha, hR] using h₂, by simp [ha, h₃]⟩

omit [IsOrderedAddMonoid G] [LinearOrder G] in
/-- A walk that is read backwards as a list of arcs. -/
private theorem Walk.exists_arcs_flip (h : Walk (fun i j => D j i) R y x w) :
    ∃ p, (distanceGraph D).IsWalk (fun _ => True) x y p ∧
      (∀ a ∈ p, R ((distanceGraph D).weight a)) ∧ (distanceGraph D).walkWeight p = w := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons y z x c w hc hR _ ih =>
    obtain ⟨p, h₁, h₂, h₃⟩ := ih
    let a : {e : V × V // D e.1 e.2 ≠ ⊤} := ⟨(z, y), by simp [hc]⟩
    have ha : (distanceGraph D).weight a = c :=
      WithTop.coe_injective ((coe_distanceGraph_weight D a).trans hc)
    refine ⟨p ++ [a], h₁.append ⟨rfl, trivial, rfl⟩, ?_, by simp [ha, h₃, add_comm]⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h₂ b hb
    · rw [List.mem_singleton.mp hb, ha]; exact hR

omit [IsOrderedAddMonoid G] [LinearOrder G] in
/-- A list of arcs as a walk with weights, in both directions. -/
theorem walk_of_arcs : ∀ {x : V} {p}, (distanceGraph D).IsWalk (fun _ => True) x y p →
    (∀ a ∈ p, R ((distanceGraph D).weight a)) →
    Walk D R x y ((distanceGraph D).walkWeight p) ∧
      Walk (fun i j => D j i) R y x ((distanceGraph D).walkWeight p)
  | _, [], h, _ => by obtain rfl : _ = y := h; simpa using ⟨Walk.nil _, Walk.nil _⟩
  | _, a :: p, ⟨h, _, hp⟩, hR => by
    subst h
    obtain ⟨h₁, h₂⟩ := walk_of_arcs hp fun b hb => hR b (List.mem_cons_of_mem _ hb)
    have ha := (coe_distanceGraph_weight D a).symm
    have hR' := hR a (by simp)
    rw [ArcGraph.walkWeight_cons]
    refine ⟨.cons ha hR' h₁, ?_⟩
    have := h₂.append (.cons (C := fun i j => D j i) (x := a.val.2) ha hR' (.nil _))
    rwa [add_zero, add_comm] at this

/-- A network with a vee-path for every distance is dispatchable. -/
theorem isDispatchable_of_hasVees [Finite V] (hd : IsRef d) (hle : ∀ i j, d i j ≤ D i j)
    (h : HasVees D d) : IsDispatchable D := by
  rw [isDispatchable_iff_hasVeePaths]
  rintro i j ⟨p, hp⟩
  have low : ∀ {r}, (distanceGraph D).IsWalk (fun _ => True) i j r → d i j ≤ _ := fun hr =>
    le_walkWeight_of_triangle hd.self hle hd.tri hr
  obtain ⟨w, hw, -⟩ := WithTop.le_coe_iff.mp (low hp)
  obtain ⟨z, a, b, ha, hb, hab⟩ := h i j w hw
  obtain ⟨p, p₁, p₂, rfl⟩ := ha.exists_arcs
  obtain ⟨q, q₁, q₂, rfl⟩ := hb.exists_arcs_flip
  refine ⟨p, q, p₁.append q₁, p₂, q₂, fun r hr => ?_⟩
  have := low hr
  rw [hw] at this
  rw [ArcGraph.walkWeight_append]
  exact hab.trans (by exact_mod_cast this)

/-- The schedules are those that respect the distances. -/
theorem HasVees.meets_iff (hle : ∀ i j, d i j ≤ D i j) (h : HasVees D d) {s : V → G} :
    (∀ i j, (s j : WithTop G) ≤ s i + D i j) ↔ ∀ i j, (s j : WithTop G) ≤ s i + d i j := by
  refine ⟨fun hs i j => ?_, fun hs i j => (hs i j).trans (add_le_add_right (hle i j) _)⟩
  cases hw : d i j with
  | top => simp
  | coe w =>
    obtain ⟨z, a, b, ha, hb, hab⟩ := h i j w hw
    obtain ⟨p, p₁, -, rfl⟩ := ha.exists_arcs
    obtain ⟨q, q₁, -, rfl⟩ := hb.exists_arcs_flip
    have hs' := isFeasiblePotential_distanceGraph_iff.mpr hs
    have h₁ := hs'.le_add_walkWeight p₁
    have h₂ := hs'.le_add_walkWeight q₁
    exact_mod_cast (by grind : s j ≤ s i + w)

omit [IsOrderedAddMonoid G] in
/-- A dispatchable network has finitely many time-points, because executing it ends. -/
theorem finite_of_isDispatchable (h : IsDispatchable D) : Finite V := by
  obtain ⟨s, l, -, -, hl⟩ :=
    h (fun _ => 0) [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  exact Set.finite_univ_iff.mp ((List.finite_toSet l).subset fun v _ => hl v)

/-- A dispatchable network has shortest distances. They are below every matrix that all its
schedules respect. -/
theorem exists_ref [Nontrivial G] (h : IsDispatchable D) : ∃ d, IsRef d ∧
    (∀ i j, d i j ≤ D i j) ∧ HasVees D d ∧ ∀ E : V → V → WithTop G,
      (∀ s : V → G, (∀ i j, (s j : WithTop G) ≤ s i + D i j) →
        ∀ i j, (s j : WithTop G) ≤ s i + E i j) → ∀ i j, d i j ≤ E i j := by
  classical
  have := finite_of_isDispatchable h
  obtain ⟨s, l, -, hs, hl⟩ := h (fun _ => 0) [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  have hs : ∀ i j, (s j : WithTop G) ≤ s i + D i j := fun i j => hs.le_add i (hl i) j (hl j)
  obtain ⟨d, hd⟩ := exists_isDist hs
  refine ⟨d, ⟨hd.self, hd.tri⟩, hd.le, fun x y w hw => ?_, fun E hE i j => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hd.walk x y w hw
    obtain ⟨p, q, hpq, hp, hq, hmin⟩ := isDispatchable_iff_hasVeePaths.mp h x y ⟨r, hr⟩
    obtain ⟨z, h₁, h₂⟩ := ArcGraph.isWalk_append.mp hpq
    exact ⟨z, _, _, (walk_of_arcs (R := (· < 0)) h₁ hp).1, (walk_of_arcs (R := (0 ≤ ·)) h₂ hq).2,
      by rw [← ArcGraph.walkWeight_append]; exact hmin r hr⟩
  · by_cases hij : i = j
    · subst hij
      rw [hd.self]
      exact WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := s i))
        (by simpa using hE s hs i i)
    have := Fintype.ofFinite V
    have hks : ∀ v, v ∈ (Finset.univ : Finset V).toList := by simp
    obtain ⟨D', hD'⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp
      ⟨s, isFeasiblePotential_distanceGraph_iff.mpr hs⟩
    refine le_trans ?_ (le_of_forall_isFeasiblePotential_of_close_eq_inr hks hD' (fun s hs =>
      isFeasiblePotential_distanceGraph_iff.mpr
        (hE s (isFeasiblePotential_distanceGraph_iff.mp hs))) hij)
    cases hw : D' i j with
    | top => exact le_top
    | coe w =>
      obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr hD' hw
      exact hd.le_walkWeight hp

end Dispatchable

end Cslib.Algorithms.TemporalNetworks.VeeWalk
