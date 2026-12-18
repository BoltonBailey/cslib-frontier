/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkEdgeAssignments

/-!
# Local tensor networks with one width per physical dart

Reindexing vertices and darts preserves both the contraction and all squared
wire widths. On the incoming shrinking geometry a local tensor can read its
two independent lists of old half-wires. Contracting the old ties gives back the
original network, even when widths vary between lanes.

## Main results

* `WidthNetwork.value_reindex` and `WidthNetwork.energy_reindex` transport the two invariants
  along equivalences respecting both endpoints.
* `Geometry.oldNetwork_inputTensor` identifies the half-wire sum with the original contraction.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- Each edge carries its own bit string. A vertex can only distinguish assignments
on its incident edges. -/
structure WidthNetwork {V E : Type*} (src dst : E → V) (K : Type*) where
  /-- Number of bits in the physical edge string. -/
  width : E → ℕ
  /-- Vertex value on a global assignment. -/
  tensor : V → ((e : E) → BitString (width e)) → K
  /-- Local dependence of the vertex value. -/
  local_eq : ∀ v a b, (∀ e, src e = v ∨ dst e = v → a e = b e) → tensor v a = tensor v b

namespace WidthNetwork

variable {V E V' E' K : Type*} {src dst : E → V} (N : WidthNetwork src dst K)

/-- Install a vertex table whose arguments are already restricted to the incident strings. -/
def ofLocal (width : E → ℕ) (table : (v : V) →
    ((e : {e : E // src e = v ∨ dst e = v}) → BitString (width e.val)) → K) :
    WidthNetwork src dst K where
  width := width
  tensor v a := table v (fun e => a e.val)
  local_eq v _ _ h := congrArg (table v) (funext fun e => h e.val e.property)

variable {src' dst' : E' → V'} (nodes : V ≃ V') (edges : E ≃ E')
    (hs : ∀ e, src' (edges e) = nodes (src e)) (ht : ∀ e, dst' (edges e) = nodes (dst e))

/-- Transport a network to numbered coordinates, retaining its exact local tensors. -/
def reindex : WidthNetwork src' dst' K where
  width e := N.width (edges.symm e)
  tensor v a := N.tensor (nodes.symm v) ((Equiv.piCongrLeft' _ edges).symm a)
  local_eq v a b agree := by
    apply N.local_eq
    intro e he
    have h : src' (edges e) = v ∨ dst' (edges e) = v := by
      rcases he with he | he
      · exact Or.inl ((hs e).trans ((congrArg nodes he).trans (nodes.apply_symm_apply v)))
      · exact Or.inr ((ht e).trans ((congrArg nodes he).trans (nodes.apply_symm_apply v)))
    exact congrArg (fun z => edges.symm_apply_apply e ▸ z) (agree _ h)

/-- Evaluate the contraction by enumerating shared edge assignments and vertices. -/
def evaluate [Fintype V] [Fintype E] [DecidableEq E] [CommSemiring K] : K :=
  ∑ bits : (e : E) → BitString (N.width e), ∏ v, N.tensor v bits

/-- The contraction is independent of the enumerations used by a particular physical layout. -/
noncomputable def value [Finite V] [Finite E] [CommSemiring K] : K :=
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  letI := Classical.decEq E
  N.evaluate

/-- Any executable enumerations of labels and vertices give the same contraction. -/
theorem value_eq_evaluate [fv : Fintype V] [fe : Fintype E] [de : DecidableEq E] [CommSemiring K] :
    N.value = N.evaluate := by
  unfold value
  congr 1 <;> apply Subsingleton.elim

/-- Changing the physical numbering leaves the contraction unchanged. -/
theorem value_reindex [Finite V] [Finite E] [Finite V'] [Finite E'] [CommSemiring K] :
    (N.reindex nodes edges hs ht).value = N.value := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite E'
  let f := Equiv.piCongrLeft' (fun e => BitString (N.width e)) edges
  rw [value_eq_evaluate, value_eq_evaluate]
  unfold evaluate
  symm
  apply Fintype.sum_equiv f
  intro b
  symm
  change (∏ v, N.tensor (nodes.symm v) (f.symm (f b))) = _
  rw [f.symm_apply_apply]
  exact nodes.symm.prod_comp (fun v => N.tensor v b)

/-- Physical energy when every actual dart has mass reciprocal to the dart count. -/
def energy [Fintype E] : ℝ := Fintype.card E * ∑ e, (N.width e : ℝ) ^ 2

/-- Numbering preserves the reciprocal masses as well as the individual widths. -/
theorem energy_reindex [Fintype E] [Fintype E'] :
    (N.reindex nodes edges hs ht).energy = N.energy := by
  unfold energy
  rw [← Fintype.card_congr edges]
  exact congrArg (_ * ·) (edges.symm.sum_comp (fun e => (N.width e : ℝ) ^ 2))

-- The two loops have widths zero and one. The empty field has a unique assignment,
-- while the bit on the other loop contributes either 2 or 3. Swap the two darts.
private example :
    let endpoint : Bool → Unit := fun _ => ()
    let net : WidthNetwork endpoint endpoint ℕ := ofLocal (fun e => if e then 1 else 0)
      (fun _ x => if x ⟨true, Or.inl rfl⟩ ⟨0, Nat.zero_lt_one⟩ then 3 else 2)
    let swapped := net.reindex (src' := endpoint) (dst' := endpoint)
      (Equiv.refl Unit) (Equiv.swap false true) (fun _ => rfl) (fun _ => rfl)
    net.value = 5 ∧ swapped.width false = 1 ∧ swapped.width true = 0 ∧ swapped.value = 5 := by
  dsimp only
  rw [value_eq_evaluate, value_eq_evaluate]
  decide

end WidthNetwork

namespace Geometry

variable {X T L K : Type*} {d : ℕ} (G : Geometry X T L d)

/-- Network on the two ends of the old physical darts of a shrinking geometry. -/
abbrev InputNetwork (K : Type*) := WidthNetwork oldPosition (oldPosition ∘ G.move) K

/-- Incident label in the old vertex's own slot numbering. -/
def incidentSlot : Dart X T L d → Fin d
  | ((_, i), _) => i

/-- Reinsert the incident label at its own vertex to obtain the original dart. -/
theorem incident_eq (e : Dart X T L d) (u : OldPosition X T L d)
    (h : oldPosition e = u) : incidentDart u (incidentSlot e) = e := h ▸ rfl

/-- Reconstruct the old dart assignment from the vertex's two lists of incident fields.
On a loop, use the outgoing field even when the two arguments differ.
The old network's equality indicator forces the fields to agree in contributing terms. -/
def oldAssignment [DecidableEq X] [DecidableEq T] [DecidableEq L] (w : Dart X T L d → ℕ)
    (u : OldPosition X T L d) (a : G.OldArgs w u) : (e : Dart X T L d) → BitString (w e) :=
  fun e =>
    if h : oldPosition e = u then incident_eq e u h ▸ a.1 (incidentSlot e)
    else if h : oldPosition (G.move e) = u then
      let eq := incident_eq (G.move e) u h
      (congrArg G.move.symm eq |>.trans (G.move.symm_apply_apply e)) ▸ a.2 (incidentSlot (G.move e))
    else fun _ => false

/-- Read the whole original tensor with the vertex's two incident field lists. -/
def inputTensor [DecidableEq X] [DecidableEq T] [DecidableEq L] (N : G.InputNetwork K)
    (u : OldPosition X T L d) (a : G.OldArgs N.width u) : K :=
  N.tensor u (G.oldAssignment N.width u a)

private theorem cast_field {I : Type*} {P : I → Type} (b : (i : I) → P i) {i j : I} (h : i = j) :
    (h ▸ b i : P j) = b j := by cases h; rfl

/-- The independent old half-wire sum recovers the value of the incoming network. -/
theorem oldNetwork_inputTensor [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] [CommSemiring K] (N : G.InputNetwork K) :
    oldNetwork N.width (G.inputTensor N) = N.value := by
  classical
  rw [oldNetwork_eq_sum_edgeArgs, WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro u _
  apply N.local_eq
  intro e he
  dsimp only [oldAssignment]
  split
  next h => exact cast_field b (incident_eq e u h)
  next hn =>
    split
    next h =>
      exact cast_field b ((congrArg G.move.symm (incident_eq (G.move e) u h)).trans
        (G.move.symm_apply_apply e))
    next hn' => exact (he.elim hn hn').elim

end Geometry

end Cslib.Circuits.Frontier.ShrinkPacking
