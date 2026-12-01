/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Relative connected components and shared representatives

In open sets of locally path-connected spaces, paths characterize equality of
relative connected components. Two open sets have equivalent families of
components if they share a set of representatives and the same joins on it.
-/

public section

/-- Points joined by a path staying in a set have the same relative connected component. -/
theorem JoinedIn.connectedComponentIn_eq {X : Type*} [TopologicalSpace X]
    {U : Set X} {x y : X} (h : JoinedIn U x y) :
    connectedComponentIn U x = connectedComponentIn U y := by
  have hpc := (isPathConnected_pathComponentIn h.source_mem).isConnected
  exact _root_.connectedComponentIn_eq (hpc.isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self h.source_mem) pathComponentIn_subset h)

/-- In an open set of a locally path-connected space, two points are joined
within the set exactly when their relative connected components agree. -/
theorem IsOpen.joinedIn_iff_connectedComponentIn_eq {X : Type*}
    [TopologicalSpace X] [LocallyPathConnectedSpace X] {U : Set X} (hU : IsOpen U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    JoinedIn U x y ↔ connectedComponentIn U x = connectedComponentIn U y := by
  refine ⟨JoinedIn.connectedComponentIn_eq, fun he => ?_⟩
  have hp := hU.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hx)
  exact (hp.joinedIn x (mem_connectedComponentIn hx) y
    (he.symm ▸ mem_connectedComponentIn hy)).mono (connectedComponentIn_subset _ _)

open Set in
/-- If two open sets have a common set of component representatives and agree on
which pairs of representatives can be joined, their components correspond bijectively.
Matched components share a representative and contain the same representatives. -/
theorem IsOpen.exists_componentEquiv_of_shared_points {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {A B S : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hsA : S ⊆ A) (hsB : S ⊆ B)
    (hcoverA : ∀ x ∈ A, ∃ y ∈ S, JoinedIn A x y)
    (hcoverB : ∀ x ∈ B, ∃ y ∈ S, JoinedIn B x y)
    (hjoin : ∀ x ∈ S, ∀ y ∈ S, JoinedIn A x y ↔ JoinedIn B x y) :
    ∃ E : {C : Set X | ∃ z ∈ A, connectedComponentIn A z = C} ≃
        {C : Set X | ∃ z ∈ B, connectedComponentIn B z = C},
      (∀ C, ∃ z ∈ S, connectedComponentIn A z = C.val ∧
        connectedComponentIn B z = (E C).val) ∧
      ∀ C, ∀ z ∈ S, z ∈ C.val ↔ z ∈ (E C).val := by
  let CA := {C : Set X | ∃ z ∈ A, connectedComponentIn A z = C}
  let CB := {C : Set X | ∃ z ∈ B, connectedComponentIn B z = C}
  have hp (c : CA) : ∃ z ∈ S, connectedComponentIn A z = c.val := by
    obtain ⟨x, hx, he⟩ := c.property
    obtain ⟨z, hz, hj⟩ := hcoverA x hx
    exact ⟨z, hz, hj.connectedComponentIn_eq.symm.trans he⟩
  choose p hpS hpA using hp
  let f (c : CA) : CB := ⟨_, p c, hsB (hpS c), rfl⟩
  have heqA (x y : X) (hx : x ∈ S) (hy : y ∈ S) :=
    hA.joinedIn_iff_connectedComponentIn_eq (hsA hx) (hsA hy)
  have heqB (x y : X) (hx : x ∈ S) (hy : y ∈ S) :=
    hB.joinedIn_iff_connectedComponentIn_eq (hsB hx) (hsB hy)
  have hinj : Function.Injective f := by
    intro a b he
    have hBj := (heqB (p a) (p b) (hpS a) (hpS b)).mpr (congrArg Subtype.val he)
    have hAj := (hjoin (p a) (hpS a) (p b) (hpS b)).mpr hBj
    exact Subtype.ext ((hpA a).symm.trans (hAj.connectedComponentIn_eq.trans (hpA b)))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨x, hx, he⟩ := b.property
    obtain ⟨y, hy, hj⟩ := hcoverB x hx
    let a : CA := ⟨_, y, hsA hy, rfl⟩
    have hAj := (heqA (p a) y (hpS a) hy).mpr (hpA a)
    have hBj := (hjoin (p a) (hpS a) y hy).mp hAj
    exact ⟨a, Subtype.ext (hBj.connectedComponentIn_eq.trans
      (hj.connectedComponentIn_eq.symm.trans he))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun c => ⟨p c, hpS c, hpA c, rfl⟩, ?_⟩
  intro c z hz
  change z ∈ c.val ↔ z ∈ (f c).val
  constructor
  · intro hm
    have hEq : connectedComponentIn A (p c) = connectedComponentIn A z :=
      connectedComponentIn_eq ((hpA c).symm ▸ hm)
    have hAj := (heqA (p c) z (hpS c) hz).mpr hEq
    have hBj := (hjoin (p c) (hpS c) z hz).mp hAj
    change z ∈ connectedComponentIn B (p c)
    exact hBj.connectedComponentIn_eq.symm ▸ mem_connectedComponentIn (hsB hz)
  · intro hm
    have hEq : connectedComponentIn B (p c) = connectedComponentIn B z :=
      connectedComponentIn_eq hm
    have hBj := (heqB (p c) z (hpS c) hz).mpr hEq
    have hAj := (hjoin (p c) (hpS c) z hz).mpr hBj
    exact (hAj.connectedComponentIn_eq.symm.trans (hpA c)) ▸ mem_connectedComponentIn (hsA hz)
