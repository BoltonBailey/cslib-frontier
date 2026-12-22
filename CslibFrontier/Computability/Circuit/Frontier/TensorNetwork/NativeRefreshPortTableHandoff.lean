/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RestoredWidths

/-!
# Restore a numbered graph after installing its public port tables

The first program installs both fixed tables beyond the old graph and
the raw indices. The second computes the copy counts and restores the
graph. The two tables survive, as does every input word below them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep PlacementTable
open NativeIndexedPayload (index_lt)
variable {n p r restored pad edges B s C : ℕ} {D K : Type}

/-- The only literals specific to the port graph are in the fixed template installer. -/
def handoffCode (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) : Code .exact 93 :=
  Code.followedBy (code ports slots edgeNumbers) NativeShape.handoffCode

/-- Public initialization needs only the physical addresses and numeric parameters. -/
@[expose] def handoffInitial (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (n p r restored edges B s external : ℕ)
    (mem : ℕ → ℕ) : Data 93 :=
  Data.banks (initial T mem)
    (NativeShape.handoffInitial T maxima src n p r restored edges B s external mem).regs

/-- Cost of installing the port templates and writing the restored tapes. -/
@[expose] def handoffTime (n p r restored edges : ℕ) :=
  let arcs := n * 2 ^ p * restored * 2 ^ r
  time p restored + (NativeShape.time n p r +
    (NativeIndexedPayload.time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4)))

/-- Scaling the base count and adding suffix lanes costs at most one copy of
the original clock per new position, including the fixed template installation. -/
theorem handoffTime_le (n p r restored edges u : ℕ) (hu : 0 < u) :
    handoffTime (u * n) p r restored edges ≤ u * 2 ^ r * handoffTime n p 0 restored edges := by
  let m := u * 2 ^ r
  let overhead := time p restored + 16
  have fixed : overhead ≤ m * overhead :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hu (Nat.two_pow_pos r))
  have eq : handoffTime (u * n) p r restored edges + m * overhead =
      m * handoffTime n p 0 restored edges + overhead := by
    simp only [handoffTime, NativeShape.time, NativeIndexedPayload.time, overhead, m, pow_add,
      pow_zero, Nat.add_zero]
    ring
  change _ ≤ m * _
  omega

variable [CommSemiring K] [Fintype D] {rate : ℚ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

private theorem copyBound {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (den : s * B ≠ 0) (one : Fits w 1)
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    ∃ W, (∀ e, N.width e ≤ W) ∧ Fits w (WireEnergyGrid.copies W B s) := by
  by_cases h : Nonempty (Fin n × BitString r)
  · let maximum := fun x => Finset.univ.sup ((plan L N).blockWidth x)
    obtain ⟨⟨v, g⟩, _, eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty maximum
    refine ⟨Finset.univ.sup maximum, ?_, ?_⟩
    · intro e
      refine le_trans ?_ (Finset.le_sup (f := maximum) (Finset.mem_univ (sourceRegion e)))
      unfold maximum
      rw [← incidentWidth_sup]
      refine le_trans ?_ (Finset.le_sup (f := incidentWidth L N (sourceRegion e))
        (Finset.mem_univ e))
      rw [incidentWidth, ite_eq_left (Or.inl rfl)]
    · let port : Fin (2 ^ p) := ⟨0, Nat.two_pow_pos p⟩
      let edge := (term.template (v, g)).anchor
      have fit := wordFit (restoredDart slots (v, port) g (.inr (.inl edge)))
      rw [restoredWidth_internal, ← indexed.header_eq] at fit
      rw [eq]
      unfold maximum
      rw [indexed.copies_eq]
      exact fit.of_le ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
        (left_ne_zero_of_mul den))).trans (Nat.le_add_right ..))
  · refine ⟨0, fun e => (h ⟨sourceRegion e⟩).elim, ?_⟩
    simpa only [WireEnergyGrid.copies, Nat.zero_div, Nat.zero_add] using one

/-- The selected refreshed graph now consumes only the actual old graph and admitted indices. -/
theorem handoff_exec {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (mem : ℕ → ℕ)
    (inputs : NativeShape.HandoffInputs T maxima src n p r restored edges)
    (beforeW : T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template)
    (beforeR : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template)
    (beforeI : src.indices + n * 2 ^ r * (2 ^ p * edges) ≤ T.widths.template)
    (separate : T.widths.template + 2 ^ p * restored ≤ T.routes.template)
    (indices : ∀ v g (port : Fin (2 ^ p)) (edge : D),
      mem (src.indices + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
        (port.val * edges + (edgeNumbers edge).val))) =
          ((indexed.indices (v, g)).val (port, edge)).val)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a, mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (den : s * B ≠ 0)
    (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    ∃ y, ExecWithin w (handoffCode ports slots edgeNumbers)
      (handoffInitial T maxima src n p r restored edges B s (slots (.inl ())).val mem) y
      (handoffTime n p r restored edges) ∧
      Stored ports slots edgeNumbers T y.mem ∧
      NativeWidths.Selected term edgeNumbers T.widths y.mem ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a < T.widths.template, y.mem a = mem a := by
  have width_le_route : T.widths.template ≤ T.routes.template :=
    (Nat.le_add_right ..).trans separate
  have width_le_max : T.widths.template ≤ maxima :=
    (Nat.le_add_right ..).trans inputs.widthTemplate
  have max_le_route : maxima ≤ T.routes.route :=
    le_trans ((Nat.le_add_right ..).trans inputs.maximaEnd) <|
      le_trans ((Nat.le_add_right ..).trans inputs.copies) <|
        le_trans ((Nat.le_add_right ..).trans inputs.headers) <|
          le_trans ((Nat.le_add_right ..).trans inputs.payload)
            ((Nat.le_add_right ..).trans inputs.widthEnd)
  have instRoom :=
    room.of_le (inputs.routeTemplate.trans (max_le_route.trans (Nat.le_add_right ..)))
  have one : Fits w 1 := instRoom.of_le <| le_trans
    (Nat.mul_pos (Nat.two_pow_pos p) (Nat.zero_lt_of_lt (slots (.inl ())).isLt))
    (Nat.le_add_left ..)
  obtain ⟨W, bound, valueRoom⟩ := copyBound L N ports hn nl slots term indexed den one wordFit
  obtain ⟨a, inst, table, frame⟩ := exec ports slots edgeNumbers T mem separate instRoom
  have kept (k : ℕ) (hk : k < T.widths.template) : a.mem k = mem k :=
    frame k (.inl hk) (.inl (hk.trans_le width_le_route))
  have idx v g (port : Fin (2 ^ p)) (edge : D) :
      a.mem (src.indices + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
        (port.val * edges + (edgeNumbers edge).val))) =
          ((indexed.indices (v, g)).val (port, edge)).val := by
    have below := (Nat.add_lt_add_left (index_lt v g port (edgeNumbers edge))
      src.indices).trans_le beforeI
    exact (kept _ below).trans (indices v g port edge)
  have oldW (e : Arc n (2 ^ p) (p + r)) :
      a.mem (T.widths.oldWidth + (arcNumber _ _ _ e).val) = N.width e :=
    (kept _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le beforeW)).trans (oldWidth e)
  have oldR (e : Arc n (2 ^ p) (p + r)) :
      a.mem (T.routes.oldRoute + (arcNumber _ _ _ e).val) =
        (arcNumber _ _ _ (L.route e)).val :=
    (kept _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le beforeR)).trans (oldRoute e)
  obtain ⟨b, refreshRun, selected, outWidths, outRoutes, preserved⟩ :=
    NativeShape.handoff_exec L N ports hn nl slots term indexed edgeNumbers T maxima W src a.mem
      inputs idx oldW oldR (fun port i => table.width port (slots (.inr i)))
      (fun port i => table.route port (slots (.inr i))) den bound valueRoom room wordFit
  obtain ⟨y, run, view⟩ := inst.followedBy refreshRun rfl
  have same : y.mem = b.mem := congrArg Data.mem view
  have row (port : Fin (2 ^ p)) (slot : Fin restored) :
      port.val * restored + slot.val < 2 ^ p * restored := by
    simpa only [Nat.mul_comm restored] using Nat.mul_add_lt_mul_of_lt_of_lt port.isLt slot.isLt
  have installed : Stored ports slots edgeNumbers T y.mem := by
    constructor
    · intro port slot
      have below := (Nat.add_lt_add_left (row port slot) _).trans_le inputs.widthTemplate
      rw [same, preserved _ below, table.width]
    · intro port slot
      have below := (Nat.add_lt_add_left (row port slot) _).trans_le inputs.routeTemplate
      rw [same, preserved _ below, table.route]
  refine ⟨y, run, installed, same.symm ▸ selected, ?_, ?_, ?_⟩
  · rw [same]
    exact outWidths
  · rw [same]
    exact outRoutes
  · intro k hk
    rw [same, preserved _ (hk.trans_le width_le_max), kept _ hk]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables
