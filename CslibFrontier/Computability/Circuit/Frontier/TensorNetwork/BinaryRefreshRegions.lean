/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering

/-!
# Old arcs incident to selected refresh regions

Each selected position or arc of the restored graph contributes at most
one region. In either direction a region has one old dart per ordered
pair of ports, giving a bound even when the two directions overlap.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh

namespace RefreshNumbering

/-- The old darts leaving or entering one of the designated refresh regions. -/
def incidentArcs {n p r : ℕ} (L : Level n (2 ^ p) (p + r)) (R : Set (Fin n × BitString r)) :
    Set (Arc n (2 ^ p) (p + r)) :=
  {a | (oldSite ((input L).edges a)).1 ∈ R ∨ (base L ((input L).edges a).1).1 ∈ R}

/-- Enlarging the set of regions retains every incident dart. -/
theorem incidentArcs_mono {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    {R S : Set (Fin n × BitString r)} (h : R ⊆ S) :
    incidentArcs L R ⊆ incidentArcs L S :=
  fun _ ha => ha.imp (@h _) (@h _)

private theorem ncard_first_le {α β γ : Type*} [Finite β] [Finite γ]
    (e : α ≃ β × γ) (R : Set β) :
    {a | (e a).1 ∈ R}.ncard ≤ Nat.card γ * R.ncard := by
  have h : {a | (e a).1 ∈ R}.ncard ≤ (R ×ˢ (Set.univ : Set γ)).ncard :=
    Set.ncard_le_ncard_of_injOn e (fun _ ha => ⟨ha, Set.mem_univ _⟩) e.injective.injOn
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.mul_comm] at h

/-- In either direction the old dart numbering has two port coordinates per region. -/
theorem ncard_incidentArcs {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    (R : Set (Fin n × BitString r)) :
    (incidentArcs L R).ncard ≤ 2 * (2 ^ p) ^ 2 * R.ncard := by
  let input := RefreshNumbering.input L
  let base := RefreshNumbering.base L
  have bound (σ : Equiv.Perm ((Fin n × BitString r) × Fin (2 ^ p))) :
      {a | (σ (input.edges a).1).1 ∈ R}.ncard ≤ (2 ^ p) ^ 2 * R.ncard := by
    have h := ncard_first_le
      (input.edges.trans ((σ.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))) R
    rwa [Nat.card_prod, Nat.card_fin, ← sq] at h
  refine (Set.ncard_union_le _ _).trans
    ((Nat.add_le_add (bound (Equiv.refl _)) (bound base)).trans ?_)
  rw [← two_mul, ← Nat.mul_assoc]

/-- The restored positions and the sources of the restored darts select old regions.
Forgetting the port needs only the numbering dimensions. -/
def regions {n p d r : ℕ} (W : Set (Arc (n * 2 ^ p) d r))
    (X : Set (Fin (n * 2 ^ p) × BitString r)) : Set (Fin n × BitString r) :=
  let region := fun x : Fin (n * 2 ^ p) × BitString r => ((finProdFinEquiv.symm x.1).1, x.2)
  region '' X ∪ (region ∘ site) '' W

/-- Every selected restored position and dart adds at most one region. -/
theorem ncard_regions {n p d r : ℕ} (W : Set (Arc (n * 2 ^ p) d r))
    (X : Set (Fin (n * 2 ^ p) × BitString r)) :
    (regions W X).ncard ≤ W.ncard + X.ncard := by
  rw [Nat.add_comm]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)

end RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
