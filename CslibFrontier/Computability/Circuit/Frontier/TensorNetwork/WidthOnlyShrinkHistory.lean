/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.AddressedContraction
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyShrinkStep
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFieldWidths

/-!
# Weighted shrinking histories for fixed widths

For a given routing tree and input widths, the iteration fixes its index set, terminal
levels, placement histories, payload codec and terminal widths. Each input network with
those widths then supplies terminal tensors and certificates for that expansion.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

/-- The degree requirements of successive shrinking steps. The final output is the port order. -/
@[expose] def AdmissibleDegrees {K : Type} (S : ShrinkGrid K) (ρ C : ℝ) (port : ℕ) :
    List ℕ → Prop
  | [] => True
  | j :: js =>
    let d := 2 ^ j
    let next := js.headD port
    (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ next) e) ∧
      BundleOrder.PhysicalBound S.rate S.allowance ρ C d next ∧ AdmissibleDegrees S ρ C port js

/-- The default at the end of the list makes the first required degree uniform even
for a zero-length shrinking prefix. -/
theorem headD_map_range (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).headD (f s) = f 0 := by
  cases s with
  | zero => rfl
  | succ s => rw [List.range_succ_eq_map]; rfl

/-- Successive physical degree estimates give the exact recursive degree list. -/
theorem AdmissibleDegrees.of_steps {K : Type} (S : ShrinkGrid K) (ρ C : ℝ) (f : ℕ → ℕ) (s : ℕ)
    (step : ∀ i < s, let d := 2 ^ f i
                     let j := f (i + 1)
                     (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
                       BundleOrder.PhysicalBound S.rate S.allowance ρ C d j) :
    AdmissibleDegrees S ρ C (f s) ((List.range s).map f) := by
  induction s generalizing f with
  | zero => trivial
  | succ s ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    let tail := f ∘ Nat.succ
    change _ ∧ _ ∧ AdmissibleDegrees S ρ C (tail s) ((List.range s).map tail)
    have head : ((List.range s).map (f ∘ Nat.succ)).headD (f (s + 1)) = f (0 + 1) :=
      headD_map_range tail s
    have h := step 0 (Nat.zero_lt_succ s)
    refine ⟨?_, ?_, ih tail (fun i hi => step (i + 1) (Nat.succ_lt_succ hi))⟩
    · rw [head]; exact h.1
    · rw [head]; exact h.2

private theorem energy_cons_of_le {ρ C P Q E mid final : ℝ} {s : ℕ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hc : 0 ≤ C) (hq : 0 ≤ Q) (hpq : Q ≤ P) (one : mid ≤ ρ * E + C * P ^ 2)
    (later : final ≤ ρ ^ s * mid + s * C * Q ^ 2) :
    final ≤ ρ ^ (s + 1) * E + (s + 1 : ℕ) * C * P ^ 2 := by
  have a := mul_le_mul_of_nonneg_left one (pow_nonneg hr s)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hpq 2)
    (show 0 ≤ (s : ℝ) * C by positivity)
  have c := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr' (n := s))
    (show 0 ≤ C * P ^ 2 by positivity)
  rw [pow_succ, Nat.cast_succ]
  linarith only [later, a, b, c]

variable {K D : Type} [CommSemiring K] [Nontrivial K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

/-- Choose the terminal levels, histories, payload codec and final widths once for all
incoming networks of widths `w`. Each expansion retains the addressed evaluations, port
records, energy estimate and kernel bounds. The decision tree also determines the
matching tape and hence the final field bound. -/
theorem weighted_history_widthOnly (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ}
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js))
    (w : Arc n (2 ^ js.headD port) (laneBits port suffix js) → ℕ)
    (tree : HasRoutingTree supplyOrder ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i))
      (codec : PayloadCodec (guessRows port suffix js n) I)
      (cw : I → Arc (beforeRefresh js n) (2 ^ port) (port + suffix) → ℕ),
      (∀ i, HasRoutingTree supplyOrder ports slots [] (B i)) ∧
      Nonempty I ∧
      ∀ N : A.Network K, N.width = w →
      ∃ M : (i : I) → (B i).Network K,
        (∀ i, (M i).width = cw i) ∧
        ShrinkDecisionTree S port suffix js A N I B M placement codec ∧
        N.value = ∑ i, (M i).value ∧
        (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
        (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
          ((placement i).terminalRecords old).Address ×
            (eval : PreparedContraction N (M i) (placement i).place
              ((placement i).terminalRecords old).Address) ×
            (js ≠ [] → OriginalPortRecords eval) ×
            PLift (eval.BoundsFieldWidths (S.kernelGrowth js)))) ∧
        ∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2 := by
  classical
  induction js generalizing n with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => A, fun _ => .nil A, PayloadCodec.empty, fun _ => w,
      fun _ => tree, ⟨()⟩, ?_⟩
    intro N hN
    refine ⟨fun _ => N, fun _ => hN, .nil A N, ?_,
      fun _ => ⟨KernelWidthHistory.identity N.width⟩,
      fun _ old => ⟨AddressedEvaluation.identity N old.Address,
        PreparedContraction.identity N old.Address, fun h => (h rfl).elim,
        ⟨PreparedContraction.boundsFieldWidths_identity N old.Address⟩⟩, ?_⟩
    · exact (Fintype.sum_unique (fun _ : Unit => N.value)).symm
    · exact fun _ => by simpa only [List.length_nil, pow_zero, one_mul, Nat.cast_zero, zero_mul,
        add_zero] using! (le_refl N.energy)
  | cons j js ih =>
    obtain ⟨pos, rate, rest⟩ := degrees
    obtain ⟨I, fi, B, place, idx, cw, trees, ⟨first⟩, spec⟩ :=
      weighted_shrink_widthOnly S A w (fun _ => expands _ _) tree pos rate
    choose T ft F history codecs cw' leaves inhabited later using
      fun i => ih rest (B i) (cw i) (trees i)
    let : (i : I) → Fintype (T i) := ft
    let joined (i : (i : I) × T i) := ShrinkVertexHistory.cons (place i.1) (history i.1 i.2)
    refine ⟨(i : I) × T i, inferInstance, fun v => F v.1 v.2, joined,
      (PayloadCodec.ofIndex idx).append codecs, fun v => cw' v.1 v.2, fun v => leaves v.1 v.2,
      ⟨⟨first, Classical.choice (inhabited first)⟩⟩, ?_⟩
    intro N hN
    obtain ⟨M, hM, eq, resources, terms, costs, _⟩ := spec N hN
    obtain ⟨initial, _, order, _, _, data⟩ := terms first
    have demands (t) := (data t).1.symm
    simp only [order] at demands
    choose H hH decisions endEq kernels evaluations energy using
      fun i => later i (M i) (hM i)
    refine ⟨fun v => H v.1 v.2, fun v => hH v.1 v.2,
      .cons place idx (place first) demands ?_ decisions, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨term, same, ord, lay, grid, rows⟩ := terms i
      exact ⟨term, same, ord, lay, grid, fun t => ⟨(rows t).1, (rows t).2.2⟩⟩
    · apply eq.trans
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => endEq i
    · exact fun ⟨i, t⟩ => (resources i).map2 KernelWidthHistory.append (kernels i t)
    · rintro ⟨i, t⟩ old
      obtain ⟨term, same, _, _, grid, _⟩ := terms i
      let previous := (place i).terminalRecords old
      obtain ⟨after, preparedAfter, _, afterWidths⟩ := evaluations i t previous
      obtain ⟨firstKernel⟩ := resources i
      obtain ⟨lastKernel⟩ := kernels i t
      have before : AddressedEvaluation N (M i) (place i).place previous.Address :=
        same.symm ▸ ((place i).addressedTerm N term).rekey (fun _ => Sum.inl)
      let preparedBefore : PreparedContraction N (M i) (place i).place previous.Address :=
        same.symm ▸ ((place i).preparedTerm N term S grid).rekey (fun _ => Sum.inl)
          (fun _ => Sum.elim some (fun _ => none))
      let transfer := (history i t).recordTransfer previous
      let direct := (place i).originalPorts N term S grid
      let lifted : OriginalPortRecords (Address := previous.Address)
          (((place i).preparedTerm N term S grid).rekey (fun _ => Sum.inl)
            (fun _ => Sum.elim some (fun _ => none))) :=
        { key := fun v u a => Sum.inl (direct.key v u a)
          read_at := fun v h bits u a => direct.read_at v h bits u a }
      let originalPorts := lifted.castNetwork same.symm
      have beforeWidths : preparedBefore.BoundsFieldWidths (S.kernelFactor (2 ^ j)) :=
        (((place i).preparedTerm_boundsFieldWidths N term S grid).rekey (fun _ => Sum.inl)
          (fun _ => Sum.elim some (fun _ => none))).castOutput same.symm
      exact ⟨before.append after transfer.embedAt (fun _ => id),
        preparedBefore.append preparedAfter transfer.embedAt transfer.recover,
        fun _ => originalPorts.append preparedAfter transfer,
        ⟨beforeWidths.append afterWidths.down firstKernel lastKernel.growth_pos
          transfer.embedAt transfer.recover⟩⟩
    · rintro ⟨i, t⟩
      have hpq := shrink_positions_le n j (laneBits port suffix js)
      exact energy_cons_of_le hr hr' hc (Nat.cast_nonneg _) (by exact_mod_cast hpq)
        (costs i) (energy i t)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
