/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortNetwork

/-!
# Refresh expansion with the index set fixed by the widths

`BundlePlan.refresh_networks_widthOnly` chooses a finite family of port templates and
admitted payloads before seeing any tensor values. Each input network of the given
widths then expands as the sum over this same family, with a kernel width history,
an energy estimate and a uniform bound on the new widths for each summand.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking SixPartyLayout Compressor

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [CommSemiring K]
  {n pad d₀ B s C : ℕ} {rate : ℚ} (P : BundlePlan X n) {G : RotationMap (Fin n) D}

variable (tensor : (X × Fin n) →
  ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)

private def ties (out : P.OutFields) (inc : P.InFields) : K :=
  ∏ e, ∏ j, tie (R := K) (out e ((P.arrival e).symm j)) (inc e j)

variable (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
  RefreshTable G (fun a => s * (z a).val) K)
variable (z : X → RefreshTie (Fin n) → Fin (B + 1))

private abbrev copies (x : X) := WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s

private abbrev Terms := (x : X) → Admitted (D := D) (P.blockWidth x) d₀ rate C
  (copies (B := B) (s := s) P x) s (S (z x)).bound

namespace PortTerm

variable {P} (t : P.PortTerm (G := G) (K := K))

omit [DecidableEq X] in
/-- Use the incoming network whose physical widths specify this bundle plan. -/
noncomputable def networkFrom (N : WidthNetwork oldSite (oldTarget P.base P.arrival) K)
    (hwidth : N.width = fun e => P.width e.1 e.2) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K :=
  letI := Classical.decEq X
  t.network fun v b => N.tensor v (hwidth.symm ▸ b)

/-- The admitted numeric indices and the shape of this very term's port template. -/
structure IndexedPayload (d₀ B s : ℕ) (rate : ℚ) (C : ℕ) where
  /-- The admitted row indices at each old region. -/
  indices (x : X) : Admitted (D := D) (P.blockWidth x) d₀ rate C
    (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (t.template x).table.bound
  /-- The number of copies agrees with the width grid. -/
  copies_eq (x : X) :
    WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s = (t.template x).copies
  /-- The header has the prescribed width. -/
  header_eq (x : X) : s = (t.template x).headerWidth
  /-- The selected rows are the payload stored in the template. -/
  payload_eq (x : X) (e : Fin n × D) : ((indices x).val e).val = (t.template x).payload e

/-- The selected term uses the fixed anchor and the exact numerical descriptor of the
fixed table at each old region's direction. -/
structure FollowsGrid (i₀ : D)
    (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K)
    (direction : X → RefreshTie (Fin n) → Fin (B + 1)) : Prop where
  /-- The selected template has the fixed outgoing anchor. -/
  anchor (x : X) : (t.template x).anchor = i₀
  /-- The selected constant-width copy is the grid's powered direction. -/
  base (x : X) : (t.template x).base = fun a => s * (direction x a).val
  /-- The selected table has the exact widths and scalars of the public grid table. -/
  table_eq (x : X) : HEq (t.template x).table (S (direction x))

end PortTerm

private def chosenTerm (i₀ : D) (fits : ∀ x a, P.blockWidth x a ≤
    ∑ _ : Fin (copies (B := B) (s := s) P x), s * (z x a).val)
    (t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z) : P.PortTerm (G := G) (K := K) where
  width x := (t x).arcWidth
  template x := PortTemplate.ofAdmitted (S (z x)) i₀ (fits x) (t x)

private def chosenTerm_indexed (i₀ : D) (fits : ∀ x a, P.blockWidth x a ≤
    ∑ _ : Fin (copies (B := B) (s := s) P x), s * (z x a).val)
    (t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z) :
    (P.chosenTerm S z i₀ fits t).IndexedPayload d₀ B s rate C :=
  ⟨t, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private def child (tensor : (X × Fin n) →
    ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)
    (i₀ : D) (fits : ∀ x a, P.blockWidth x a ≤
      ∑ _ : Fin (copies (B := B) (s := s) P x), s * (z x a).val)
    (t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K :=
  (P.chosenTerm S z i₀ fits t).network tensor

private theorem child_value (i₀ : D)
    (fits : ∀ x a, P.blockWidth x a ≤
      ∑ _ : Fin (copies (B := B) (s := s) P x), s * (z x a).val)
    (t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z) (pad : ℕ) :
    (P.child (pad := pad) S z tensor i₀ fits t).value =
      ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h *
        ∑ b : P.Bundles, ∏ x, (S (z x)).grouped i₀ (P.blockWidth x)
          (copies (B := B) (s := s) P x) s
          (P.blockEnds h.1 h.2 b x) (fun e => ((t x).val e).val) := by
  classical
  refine ((P.chosenTerm S z i₀ fits t).value_network tensor pad).trans ?_
  refine sum_congr rfl fun h _ => congrArg (P.oldProduct tensor h * ·) ?_
  refine sum_congr rfl fun b _ => prod_congr rfl fun x _ => ?_
  exact (PortTemplate.grouped_eq_sum_value (S (z x)) i₀ (fits x) (t x)
    (P.blockEnds h.1 h.2 b x)).symm

private theorem sum_children (i₀ : D)
    (fits : ∀ x a, P.blockWidth x a ≤
      ∑ _ : Fin (copies (B := B) (s := s) P x), s * (z x a).val)
    (expansion : ∀ out inc,
      P.ties (K := K) out inc =
        ∑ t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z,
          ∑ b : P.Bundles, ∏ x, (S (z x)).grouped i₀ (P.blockWidth x)
            (copies (B := B) (s := s) P x) s
            (P.blockEnds out inc b x) (fun e => ((t x).val e).val))
    (locality : ∀ v a b,
      (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v → a e = b e) →
        tensor v a = tensor v b) :
    (WidthNetwork.mk (src := oldSite) (dst := oldTarget P.base P.arrival)
      (fun e => P.width e.1 e.2) tensor locality).value =
      ∑ t : Terms (d₀ := d₀) (rate := rate) (C := C) P S z,
        (P.child (pad := pad) S z tensor i₀ fits t).value := by
  classical
  let T := Terms (d₀ := d₀) (rate := rate) (C := C) P S z
  calc
    _ = ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h * P.ties (K := K) h.1 h.2 :=
      P.value_eq_sum_ties tensor locality
    _ = ∑ h : P.OutFields × P.InFields, ∑ t : T, P.oldProduct tensor h *
        ∑ b : P.Bundles, ∏ x, (S (z x)).grouped i₀ (P.blockWidth x)
          (copies (B := B) (s := s) P x) s
          (P.blockEnds h.1 h.2 b x) (fun e => ((t x).val e).val) := by
      refine sum_congr rfl fun h _ => ?_
      rw [← mul_sum]
      exact congrArg (P.oldProduct tensor h * ·) (expansion h.1 h.2)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => (P.child_value tensor S z i₀ fits t pad).symm

omit [DecidableEq X] in
/-- The raw index and selected port terms depend only on the bundle plan. Installing
these terms on any network with the plan's widths gives the full refresh expansion. -/
theorem refresh_networks_widthOnly [Nontrivial K] (i₀ : D)
    (expand : RefreshExpands G i₀ d₀ B s S rate C)
    (hf : 1 + Fintype.card D ≤ d₀) :
    let pad := d₀ - (1 + Fintype.card D)
    ∃ (m : ℕ) (idx : P.RawIndex S d₀ rate C (Fin m))
      (term : Fin m → P.PortTerm (G := G) (K := K)),
      0 < m ∧
      (∀ k, (term k).FollowsGrid i₀ S idx.direction ∧
        ∃ data : (term k).IndexedPayload d₀ B s rate C,
          ∀ x e, ((data.indices x).val e).val = ((idx.rows k) x).val e) ∧
      ∀ (N : WidthNetwork oldSite (oldTarget P.base P.arrival) K)
        (hwidth : N.width = fun e => P.width e.1 e.2),
        N.value = ∑ k, ((term k).networkFrom (pad := pad) N hwidth).value ∧
        (∀ k, Nonempty (KernelWidthHistory N.width
          ((term k).networkFrom (pad := pad) N hwidth).width (kernelFactor S))) ∧
        (∀ k, ((term k).networkFrom (pad := pad) N hwidth).energy ≤
          (d₀ + 2 * (rate : ℝ)) * N.energy + C * (Fintype.card (X × Fin n) : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ k e, ((term k).networkFrom (pad := pad) N hwidth).width e ≤
          (W + 1) * max n (s + univ.sup (fun y => (S y).bound))) := by
  classical
  let pad := d₀ - (1 + Fintype.card D)
  obtain ⟨z, dirs, fits, expansion, _⟩ := expand X P
  let T := Terms (d₀ := d₀) (rate := rate) (C := C) P S z
  let index := Fintype.equivFin T
  let idx : P.RawIndex S d₀ rate C (Fin (Fintype.card T)) :=
    RawIndex.ofAdmitted P S z dirs index.symm
  refine ⟨Fintype.card T, idx, fun k => P.chosenTerm S z i₀ fits (index.symm k), ?_, ?_, ?_⟩
  · rw [Fintype.card_pos_iff]
    by_contra none
    rw [not_nonempty_iff] at none
    have identity := expansion (fun _ _ _ => false) (fun _ _ _ => false)
    rw [Fintype.sum_eq_zero _ fun t => (none.false t).elim] at identity
    simp [tie] at identity
  · intro k
    exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => HEq.rfl⟩,
      P.chosenTerm_indexed S z i₀ fits (index.symm k), fun _ _ => rfl⟩
  intro N hwidth
  cases N with
  | mk w tensor locality =>
    change w = _ at hwidth
    subst w
    let make (t : T) := P.child (pad := pad) S z tensor i₀ fits t
    have same (k : Fin (Fintype.card T)) :
        (P.chosenTerm S z i₀ fits (index.symm k)).networkFrom (pad := pad)
          ⟨_, tensor, locality⟩ rfl = make (index.symm k) := rfl
    simp only [same]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (P.sum_children (pad := pad) tensor S z i₀ fits expansion locality).trans ?_
      exact Fintype.sum_equiv index _ _ fun t =>
        congrArg (fun k => (make k).value) (index.symm_apply_apply t).symm
    · intro k
      exact ⟨P.kernelWidths S z (index.symm k) pad⟩
    · intro k
      have energy := P.physical_energy hf rate C
        (fun x => (index.symm k x).arcWidth) (fun x => (index.symm k x).property)
      simpa only [make, pad, child, PortTerm.network, chosenTerm, WidthNetwork.energy,
        Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type] using energy
    · intro W hW k e
      exact P.slotWidth_le S (fun a j => hW (a, j)) z (index.symm k) e

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
