/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRegisterBuilder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshDemandOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RestoredWidths

/-!
# Compact registers for the widths of a refresh

A refresh of a numbered binary level `L` (`RefreshNumbering`) regroups the old darts at each
region `y` into bundles, and the selected refresh term (`BundlePlan.PortTerm`) adds expander arcs
whose widths are a number of copies of a header plus an index word. A compact head computes such
widths with a register program (`Recipe.CompactReg`). This module emits the registers for one
region and one restored arc, reading the widths of the old darts and the refresh words from
registers that are already in the program.

The widths that a region `y` reads are the widths of its refresh ties, each the width of an old
dart leaving or entering `y` (`RefreshNumbering.planTieArc`). The number of copies of the region
is the largest tie width divided by `power * res`, plus one: a single `gridCopies` register over
the ties, listed by `tieEnum`. A restored arc of the region is an external bundle, whose width is
the sum of the widths of its old darts; an expander arc, whose width is `power` times the number
of copies plus an index word; or a padding arc, of width `0`.

Each emitted register holds the exact value once that value is at most the register cap, and
each emitted instruction is `CompactReg.Bounded` once the registers it reads are.

## Main definitions

* `RefreshNumbering.emitRegionCopies`: emit the number of copies of a region.
* `RefreshNumbering.emitRestoredArcWidth`: emit the width of a restored arc.

## Main results

* `RefreshNumbering.emitRegionCopies_sound`: the emitted register holds the number of copies.
* `RefreshNumbering.emitRestoredArcWidth_sound`: the emitted register holds the restored width.
* `RefreshNumbering.emitRegionCopies_bounded`, `RefreshNumbering.emitRestoredArcWidth_bounded`:
  the emitted instructions are bounded.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap Turing.MultiTapeTM BundlePlan.NativeRegionAdmission

variable {K : Type} {n p r : ℕ} (L : Level n (2 ^ p) (p + r))

/-- Emit the number of copies of region `y` as one `gridCopies` register over its ties, where
`midReg` gives the register holding the width of each old dart. -/
def emitRegionCopies (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) : ℕ × List CompactReg :=
  emitReg prog
    (.gridCopies ((tieEnum (2 ^ p)).map fun a => midReg (planTieArc L y a)) (power * res))

/-- **The copy-count register holds the number of copies** of the region, when the registers
`midReg` hold the tie widths and the number of copies is at most the cap `bound`. -/
theorem emitRegionCopies_sound (N : L.Network K) (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) {bound : ℕ} {input : List Bool}
    {prog : List CompactReg}
    (hmid : ∀ a, RegHolds bound input prog (midReg (planTieArc L y a))
      (N.width (planTieArc L y a)))
    (hbd : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power ≤ bound) :
    RegHolds bound input (emitRegionCopies L res power y midReg prog).2
      (emitRegionCopies L res power y midReg prog).1
      (WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power) := by
  have hmax : listMax ((plan L N).blockWidth y) (tieEnum (2 ^ p)) =
      Finset.univ.sup ((plan L N).blockWidth y) :=
    le_antisymm (listMax_le fun a _ => Finset.le_sup (Finset.mem_univ a))
      (Finset.sup_le fun a _ => le_listMax (mem_tieEnum a))
  rw [WireEnergyGrid.copies, ← hmax] at hbd ⊢
  exact RegHolds.emitReg_gridCopies_map
    (fun a _ => (blockWidth_eq_planTieArc L N y a).symm ▸ hmid a) hbd

/-- Appending the copy-count instruction to a bounded program keeps it bounded, when the tie
registers and `res * power` are at most `M` and the number of ties is at most `L'`. -/
theorem emitRegionCopies_bounded (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) {M L' B : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L' B) (hmid : ∀ a, midReg (planTieArc L y a) ≤ M)
    (hL : (tieEnum (2 ^ p)).length ≤ L') (hM : res * power ≤ M) :
    ∀ g ∈ (emitRegionCopies L res power y midReg prog).2, g.Bounded M L' B :=
  emitReg_bounded hp ⟨by simpa using hL, List.forall_mem_map.mpr fun a _ => hmid a,
    Nat.mul_comm res power ▸ hM⟩

/-- Emit the width of the restored arc `arc` of the refreshed level. An external bundle sums the
registers `midReg` of its old darts; an expander arc emits the copy count of its region and adds
`power` times it to its index word, held in register `refWordReg`; a padding arc emits `0`. -/
def emitRestoredArcWidth {D : Type} {d₀ pad : ℕ} (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ) (prog : List CompactReg) :
    ℕ × List CompactReg :=
  match (output L ports hn nl slots).edges.symm arc with
  | ((y, portIdx), .inl ()) =>
    emitReg prog (.sum (List.ofFn fun k : Fin (2 ^ p) =>
      midReg ((input L).edges.symm ((y, portIdx), k))))
  | ((y, portIdx), .inr (.inl dir)) =>
    let (rCop, p1) := emitRegionCopies L res power y midReg prog
    emitReg p1 (.linear rCop power (refWordReg y portIdx dir))
  | (_, .inr (.inr _)) =>
    emitReg prog (.const 0)

/-- **The restored-width register holds the width of the restored arc** in the network of a
selected refresh term `term` with indexed payload `indexed`. The arc is slot `s` of port
`portIdx` of region `(x, g)`. For an external bundle, the registers `midReg` must hold the widths
of its old darts. For an expander slot in direction `dir`, they must hold the widths of the ties
of the region, and the register `refWordReg (x, g) portIdx dir` must hold the index word. The
width must be at most the cap `bound`. -/
theorem emitRestoredArcWidth_sound {D : Type} [CommSemiring K] [Fintype D] {d₀ pad : ℕ}
    (N : L.Network K) (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    {res power : ℕ} {rate : ℚ} {C : ℕ}
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (indexed : term.IndexedPayload d₀ res power rate C)
    (x : Fin n) (portIdx : Fin (2 ^ p)) (g : BitString r) (s : Slot D pad)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    {bound : ℕ} {inp : List Bool} {prog : List CompactReg}
    (hext : s = .inl () → ∀ k,
      RegHolds bound inp prog (midReg ((input L).edges.symm (((x, g), portIdx), k)))
        (N.width ((input L).edges.symm (((x, g), portIdx), k))))
    (hties : ∀ dir, s = .inr (.inl dir) → ∀ a,
      RegHolds bound inp prog (midReg (planTieArc L (x, g) a)) (N.width (planTieArc L (x, g) a)))
    (href : ∀ dir, s = .inr (.inl dir) →
      RegHolds bound inp prog (refWordReg (x, g) portIdx dir)
        ((indexed.indices (x, g)).val (portIdx, dir)).val)
    (hbd : (termNetwork L N hn nl slots term).width (restoredDart slots (x, portIdx) g s) ≤
      bound) :
    RegHolds bound inp
      (emitRestoredArcWidth L ports hn nl slots res power (restoredDart slots (x, portIdx) g s)
        midReg refWordReg prog).2
      (emitRestoredArcWidth L ports hn nl slots res power (restoredDart slots (x, portIdx) g s)
        midReg refWordReg prog).1
      ((termNetwork L N hn nl slots term).width (restoredDart slots (x, portIdx) g s)) := by
  have harc : (output L ports hn nl slots).edges.symm (restoredDart slots (x, portIdx) g s) =
      (((x, g), portIdx), s) :=
    (output L ports hn nl slots).edges.symm_apply_apply (((x, g), portIdx), s)
  unfold emitRestoredArcWidth
  rw [harc]
  rcases s with ⟨⟩ | dir | _
  · rw [restoredWidth_external] at hbd ⊢
    exact RegHolds.emitReg_sum_ofFn (hext rfl) hbd
  · set c := WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (x, g))) res power
    rw [restoredWidth_internal, ← indexed.copies_eq, ← indexed.header_eq, ← indexed.payload_eq]
      at hbd ⊢
    -- If `power = 0`, the copy register is multiplied by `0`, so its capped value does not
    -- matter. Otherwise the copy count is at most the width, hence at most `bound`.
    obtain ⟨v, hv, hvc⟩ : ∃ v,
        RegHolds bound inp (emitRegionCopies L res power (x, g) midReg prog).2
          (emitRegionCopies L res power (x, g) midReg prog).1 v ∧ v * power = c * power := by
      rcases Nat.eq_zero_or_pos power with h0 | hpos
      · exact ⟨_, ⟨emitReg_lt .., rfl⟩, by simp [h0]⟩
      · exact ⟨c, emitRegionCopies_sound L N res power (x, g) midReg (hties dir rfl)
          ((Nat.le_mul_of_pos_right c hpos).trans ((Nat.le_add_right ..).trans hbd)), rfl⟩
    have h := RegHolds.emitReg_linear hv ((href dir rfl).mono (emitReg_prefix ..)) (by rwa [hvc])
    rwa [hvc] at h
  · rw [restoredWidth_padding]
    exact RegHolds.emitReg_const (Nat.zero_le bound)

/-- Appending the restored-width instructions to a bounded program keeps it bounded, when the
registers named by `midReg` and `refWordReg`, `res * power`, `power` and the length of `prog` are
at most `M`, and `2 ^ p` and the number of ties are at most `L'`. -/
theorem emitRestoredArcWidth_bounded {D : Type} {d₀ pad : ℕ} (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ) (prog : List CompactReg)
    {M L' B : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L' B) (hmid : ∀ a, midReg a ≤ M)
    (href : ∀ y k d, refWordReg y k d ≤ M) (hL : max (2 ^ p) (tieEnum (2 ^ p)).length ≤ L')
    (hM : max prog.length (max (res * power) power) ≤ M) :
    ∀ g ∈ (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).2,
      g.Bounded M L' B := by
  unfold emitRestoredArcWidth
  rcases (output L ports hn nl slots).edges.symm arc with ⟨⟨y, portIdx⟩, ⟨⟩ | dir | _⟩
  · exact emitReg_bounded hp (.sum_ofFn (by omega) fun _ => hmid _)
  · exact emitReg_bounded
      (emitRegionCopies_bounded L res power y midReg prog hp (fun _ => hmid _) (by omega)
        (by omega))
      ⟨by omega, by omega, href y portIdx dir⟩
  · exact emitReg_bounded hp (Nat.zero_le _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
