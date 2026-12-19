/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Multipede
public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal.MultipedeFiber

/-!
# Twin-affine resolved graphs and multipede resolution

Defines the `1`-WL structural predicates `wl1Class`, `IsWL1Twin`, `IsWL1Gadget`,
`IsTwinAffineResolved`, and `TwinAffineResolvedGI`, and proves that every uncolored spine-anchored
multipede graph (`0 < s`, row weights `≥ 2`) satisfies `IsTwinAffineResolved`.

## Main definitions

* `wl1Class`, `IsWL1Twin`, `IsWL1Gadget`: stable `1`-WL color classes, `K₂` twin pairs, and
  multi-vertex non-twin gadget classes.
* `IsTwinAffineResolved`, `TwinAffineResolvedGI`: structural predicate for graphs whose stable
  `1`-WL classes decompose into singletons, `K₂` twin pairs, and independent `𝔽₂`-affine-flat
  parity gadgets.

## Main results

* `isTwinAffineResolved_multipedeGraph`: every uncolored spine-anchored multipede satisfies
  `IsTwinAffineResolved`.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open SimpleGraph Finset Internal

/-- Stable 1-WL color class of vertex `u` in a finite simple graph `G`. -/
@[expose] def wl1Class {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v =>
    G.stableColoring (fun _ => ()) v = G.stableColoring (fun _ => ()) u

/-- `u` belongs to a 2-vertex `K₂` twin-pair color class under stable 1-WL. -/
@[expose] def IsWL1Twin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  (wl1Class G u).card = 2 ∧ ∃ v ∈ wl1Class G u, G.Adj u v

/-- `u` belongs to a multi-vertex non-twin gadget color class under stable 1-WL. -/
@[expose] def IsWL1Gadget {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  2 ≤ (wl1Class G u).card ∧ ¬ IsWL1Twin G u

/-- Structural predicate characterizing finite simple graphs whose stable 1-WL color classes
decompose into singletons, `K₂` twin pairs, and independent `𝔽₂`-affine-flat parity gadgets. -/
structure IsTwinAffineResolved {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  /-- No edges occur within or between non-twin multi-vertex gadget classes. -/
  gadget_indep : ∀ u v, IsWL1Gadget G u → IsWL1Gadget G v → ¬ G.Adj u v
  /-- Any edge between twin vertices stays inside a single 2-element twin pair. -/
  twin_adj_same_class : ∀ u v, IsWL1Twin G u → IsWL1Twin G v → G.Adj u v →
    G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v
  /-- Vertices of each gadget class are uniquely addressed by their active twin incidences. -/
  gadget_twin_inj : ∀ u₁ u₂, IsWL1Gadget G u₁ →
    G.stableColoring (fun _ => ()) u₂ = G.stableColoring (fun _ => ()) u₁ →
    (∀ t, IsWL1Twin G t → (wl1Class G t ∩ G.neighborFinset u₁).card = 1 →
      (G.Adj u₁ t ↔ G.Adj u₂ t)) → u₁ = u₂
  /-- Active twin incidences of each gadget class are closed under `x ⊕ y ⊕ z` over `𝔽₂`. -/
  gadget_affine_closed : ∀ u₁ u₂ u₃, IsWL1Gadget G u₁ →
    G.stableColoring (fun _ => ()) u₂ = G.stableColoring (fun _ => ()) u₁ →
    G.stableColoring (fun _ => ()) u₃ = G.stableColoring (fun _ => ()) u₁ →
    ∃ u₄, G.stableColoring (fun _ => ()) u₄ = G.stableColoring (fun _ => ()) u₁ ∧
      ∀ t, IsWL1Twin G t → (wl1Class G t ∩ G.neighborFinset u₁).card = 1 →
        decide (G.Adj u₄ t) =
          (decide (G.Adj u₁ t) ^^ decide (G.Adj u₂ t) ^^ decide (G.Adj u₃ t))

/-- A `GraphIsomorphismInstance` is twin-affine resolved when the induced simple graph of its
first input graph satisfies `IsTwinAffineResolved`. -/
@[expose] def TwinAffineResolvedGI (x : Cslib.Complexity.GraphIsomorphismInstance) : Prop :=
  IsTwinAffineResolved x.first.induced

private theorem wl1Class_multipedeGraph {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) :
    wl1Class (multipedeGraph A b) u =
      Finset.univ.filter fun v => vertexFiber v = vertexFiber u := by
  ext v
  simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
  exact multipedeGraph_stableColoring_eq_iff A hs hrow b v u

private theorem isWL1Twin_multipedeGraph_iff {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) :
    IsWL1Twin (multipedeGraph A b) u ↔ ∃ (i : Fin s) (x : ZMod 2), u = .foot i x := by
  have hcls := wl1Class_multipedeGraph A hs hrow b
  refine ⟨fun ⟨_, v, hv, hadj⟩ => ?_, fun ⟨i, x, hu⟩ => ?_⟩
  · rw [hcls, Finset.mem_filter] at hv
    cases u <;> cases v <;> simp only [vertexFiber] at hv <;> cases hv.2
    · exact ⟨_, _, rfl⟩
    all_goals simp at hadj
  · subst hu
    have hcard : (wl1Class (multipedeGraph A b) (.foot i x)).card = 2 := by
      rw [hcls, card_filter_vertexFiber A hrow b]
      rfl
    refine ⟨hcard, .foot i (x + 1), ?_,
      (multipedeGraph_adj_foot_foot ..).2 ⟨rfl, left_ne_add.2 one_ne_zero⟩⟩
    rw [hcls, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩

private theorem isWL1Gadget_multipedeGraph_iff {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) :
    IsWL1Gadget (multipedeGraph A b) u ↔ ∃ j α hα, u = .parity j α hα := by
  have hcls := wl1Class_multipedeGraph A hs hrow b
  have htwin := isWL1Twin_multipedeGraph_iff A hs hrow b
  refine ⟨fun ⟨h2, hnt⟩ => ?_, fun ⟨j, α, hα, hu⟩ => ?_⟩
  · rw [hcls, card_filter_vertexFiber A hrow b] at h2
    cases u with
    | foot i x => exact absurd ((htwin _).2 ⟨i, x, rfl⟩) hnt
    | parity j α hα => exact ⟨j, α, hα, rfl⟩
    | segHub _ | clsHub _ | tailMid | tailLeaf => simp [vertexFiber, fiberCard] at h2
  · subst hu
    refine ⟨?_, fun ht => by
      obtain ⟨_, _, hc⟩ := (htwin _).1 ht
      cases hc⟩
    rw [hcls, card_filter_vertexFiber A hrow b]
    have h1 : 1 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1 := by
      have := hrow j
      omega
    exact (Nat.pow_le_pow_right (by decide) h1 : 2 ^ 1 ≤ _)

/-- **Every spine-anchored multipede is twin-affine resolved:** for every `A` with `0 < s` and
row weights `≥ 2` and every twist `b`, `multipedeGraph A b` satisfies `IsTwinAffineResolved`. -/
theorem isTwinAffineResolved_multipedeGraph {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) :
    IsTwinAffineResolved (multipedeGraph A b) := by
  let G := multipedeGraph A b
  have hcls := wl1Class_multipedeGraph A hs hrow b
  have htwin := isWL1Twin_multipedeGraph_iff A hs hrow b
  have hgad := isWL1Gadget_multipedeGraph_iff A hs hrow b
  have hcard_inter (j : Fin m) (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j)
      (i : Fin s) (x : ZMod 2) :
      (wl1Class G (.foot i x) ∩ G.neighborFinset (.parity j α hα)).card =
        if A j i ≠ 0 then 1 else 0 := by
    have hset : wl1Class G (.foot i x) ∩ G.neighborFinset (.parity j α hα) =
        (G.neighborFinset (.parity j α hα)).filter (vertexFiber · = .foot i) := by
      ext z
      rw [Finset.mem_inter, hcls, Finset.mem_filter, Finset.mem_filter, and_comm]
      simp [vertexFiber]
    rw [hset, card_neighborFinset_filter_vertexFiber A hrow b]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    obtain ⟨j₁, α₁, hα₁, rfl⟩ := (hgad u).1 hu
    obtain ⟨j₂, α₂, hα₂, rfl⟩ := (hgad v).1 hv
    exact not_multipedeGraph_adj_parity_parity j₁ α₁ hα₁ j₂ α₂ hα₂
  · intro u v hu hv hadj
    obtain ⟨i₁, x₁, rfl⟩ := (htwin u).1 hu
    obtain ⟨i₂, x₂, rfl⟩ := (htwin v).1 hv
    obtain ⟨rfl, _⟩ := (multipedeGraph_adj_foot_foot i₁ x₁ i₂ x₂).1 hadj
    exact (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).2 rfl
  · intro u₁ u₂ hu₁ hcol hinc
    obtain ⟨j, α₁, hα₁, rfl⟩ := (hgad u₁).1 hu₁
    have hf := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol
    cases u₂ <;> simp only [vertexFiber] at hf <;> cases hf
    rename_i α₂ hα₂
    simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
    funext k
    have hact : (wl1Class G (.foot k.val (α₁ k)) ∩
        G.neighborFinset (.parity j α₁ hα₁)).card = 1 := by
      rw [hcard_inter, ite_eq_left k.property]
    have hadj₂ := (hinc (.foot k.val (α₁ k)) ((htwin _).2 ⟨k.val, α₁ k, rfl⟩) hact).1
      ((multipedeGraph_adj_parity_foot ..).2 ⟨k.property, rfl⟩)
    exact ((multipedeGraph_adj_parity_foot j α₂ hα₂ k.val _).1 hadj₂).2.symm
  · intro u₁ u₂ u₃ hu₁ hcol₂ hcol₃
    obtain ⟨j, α₁, hα₁, rfl⟩ := (hgad u₁).1 hu₁
    have hf₂ := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol₂
    have hf₃ := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol₃
    cases u₂ <;> simp only [vertexFiber] at hf₂ <;> cases hf₂
    rename_i α₂ hα₂
    cases u₃ <;> simp only [vertexFiber] at hf₃ <;> cases hf₃
    rename_i α₃ hα₃
    have hα₄ : ∑ u, (α₁ u + α₂ u + α₃ u) = b j := by
      simp only [Finset.sum_add_distrib, hα₁, hα₂, hα₃, CharTwo.add_self_eq_zero, zero_add]
    refine ⟨.parity j (fun u => α₁ u + α₂ u + α₃ u) hα₄,
      (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).2 rfl, fun t ht hcard => ?_⟩
    obtain ⟨i, x, rfl⟩ := (htwin t).1 ht
    rw [hcard_inter] at hcard
    have hi : A j i ≠ 0 := by
      by_contra hz
      simp [hz] at hcard
    have hp (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
        decide (G.Adj (.parity j α hα) (.foot i x)) = decide (α ⟨i, hi⟩ = x) :=
      Bool.eq_iff_iff.2
        ⟨fun h => decide_eq_true ((multipedeGraph_adj_parity_foot j α hα i x).1
            (of_decide_eq_true h)).2,
         fun h => decide_eq_true ((multipedeGraph_adj_parity_foot ..).2 ⟨hi, of_decide_eq_true h⟩)⟩
    rw [hp, hp, hp, hp]
    exact (show ∀ a₁ a₂ a₃ c : ZMod 2,
      decide (a₁ + a₂ + a₃ = c) =
        (decide (a₁ = c) ^^ decide (a₂ = c) ^^ decide (a₃ = c)) by decide)
      (α₁ ⟨i, hi⟩) (α₂ ⟨i, hi⟩) (α₃ ⟨i, hi⟩) x

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
