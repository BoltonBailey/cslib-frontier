/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder

/-!
# Degree refresh on a numbered level for fixed widths

The input widths determine a bundle plan. Its raw index supplies one decoder for
every network with those widths. Transporting each port term along the numbering
also fixes each output width before any tensors are chosen.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh RotationMap Finset Compressor

/-- The bundle plan of a numbered level read from its widths alone. It is definitionally the
plan `RefreshNumbering.plan L N` of any network `N` with these widths. -/
private def RefreshNumbering.widthPlan {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    (w : Arc n (2 ^ p) (p + r) → ℕ) : BundlePlan (Fin n × BitString r) (2 ^ p) :=
  ⟨base L, arrival L, fun e j => w ((input L).edges.symm (e, j))⟩

/-- Width-only form of the raw refresh networks with the fixed grid: the number of summands, their
decoder and their output widths depend only on the incoming widths `w`. -/
theorem Level.refresh_networks_widthOnly {K D : Type} [CommSemiring K] [Nontrivial K]
    [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (w : Arc n (2 ^ p) (p + r) → ℕ)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (dec : SelectionDecoder ((Fin n × BitString r) → Fin (2 ^ p) × D → ℕ) (Fin m))
      (cw : Fin m → Arc (n * 2 ^ p) d₀ r → ℕ),
      0 < m ∧ ∀ nets : L.Network K, nets.width = w →
      ∃ (child : Fin m → (L.refresh ports hn nl slots).Network K)
        (idx : (RefreshNumbering.plan L nets).RawIndex S d₀ rate C (Fin m)),
        SelectionDecoder.refresh idx = dec ∧ (∀ k, (child k).width = cw k) ∧
        nets.value = ∑ t, (child t).value ∧
        (∀ t, Nonempty (KernelWidthHistory nets.width (child t).width
          (BundlePlan.kernelFactor S))) ∧
        (∀ t, (child t).energy ≤ (d₀ + 2 * (rate : ℝ)) * nets.energy +
          C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
        (∀ k, ∃ t : (RefreshNumbering.plan L nets).PortTerm (G := ports) (K := K),
          child k = RefreshNumbering.termNetwork L nets hn nl slots t ∧
            t.FollowsGrid i₀ S idx.direction ∧ ∃ data : t.IndexedPayload d₀ B s rate C,
              ∀ x e, ((data.indices x).val e).val = ((idx.rows k) x).val e) ∧
        (∀ W, (∀ e, nets.width e ≤ W) → ∀ t e, (child t).width e ≤
          (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound))) := by
  classical
  have hf : 1 + Fintype.card D ≤ d₀ := by
    have h := Fintype.card_congr slots
    simp only [Slot, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
    omega
  let input := RefreshNumbering.input L
  let plan := RefreshNumbering.widthPlan L w
  let output := RefreshNumbering.output L ports hn nl slots
  obtain ⟨m, idx, term, positive, terms, spec⟩ :=
    plan.refresh_networks_widthOnly S i₀ expand hf
  refine ⟨m, SelectionDecoder.refresh idx,
    fun k e => plan.slotWidth (term k).width (output.edges.symm e), positive, ?_⟩
  intro nets hnets
  subst w
  let old := input.network nets
  obtain ⟨eq, resources, energy, width⟩ := spec old rfl
  let child (k : Fin m) : (L.refresh ports hn nl slots).Network K :=
    output.network ((term k).networkFrom old rfl)
  refine ⟨child, idx, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((input.value nets).symm.trans eq).trans (sum_congr rfl fun k _ => ?_)
    exact (output.value _).symm
  · intro t
    obtain ⟨fields⟩ := resources t
    refine ⟨fields.reindex input.edges output.edges.symm ?_ (fun _ => rfl)⟩
    intro e
    change nets.width (input.edges.symm (input.edges e)) = nets.width e
    rw [input.edges.symm_apply_apply]
  · intro t
    have card : (Fintype.card ((Fin n × BitString r) × Fin (2 ^ p)) : ℝ) =
        (n : ℝ) * 2 ^ (p + r) := by
      simp only [Fintype.card_prod, Fintype.card_fin, BitString.card, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add]
      ring
    calc
      _ = ((term t).networkFrom old rfl).energy := output.energy _
      _ ≤ (d₀ + 2 * (rate : ℝ)) * old.energy +
          C * (Fintype.card ((Fin n × BitString r) × Fin (2 ^ p)) : ℝ) ^ 2 := energy t
      _ = _ := by rw [show old.energy = nets.energy from input.energy nets, card]
  · exact fun k => ⟨term k, rfl, terms k⟩
  · intro W hW t e
    exact width W (fun a => hW (input.edges.symm a)) t (output.edges.symm e)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
