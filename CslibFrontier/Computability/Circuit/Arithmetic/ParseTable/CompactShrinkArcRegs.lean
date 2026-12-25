/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHiddenRegs

/-!
# Compact registers for the width of one output arc of a shrinking step

A compact shrinking leaf computes widths with a register program of `Recipe.CompactReg`
instructions (see `CompactShrinkHiddenRegs`). This file adds the emitter for the width of a single
numbered output arc of a shrinking step. A padding arc has width zero. Any other output arc is a
retained slot `idx` of the supply wire `e` of a motif `m`, and its width is the balanced piece
`idx` of the packed width of that supply wire into `keptCount` pieces. The packed width is the
grid copy count of `m` times the base power plus the selected payload word. The emitter computes
the copy count with `BinaryLane.ShrinkVertexStep.emitMotifBatch` at the single motif `m`, then the
packed width and its piece.

## Main definitions

* `BinaryLane.ShrinkVertexStep.emitArcWidth`: the width of one output arc, in at most five
  registers.

## Main results

* `BinaryLane.ShrinkVertexStep.emitArcWidth_bounded`: its instructions satisfy
  `CompactReg.Bounded`.
* `BinaryLane.ShrinkVertexStep.emitArcWidth_sound`: its last register holds the width of the arc in
  the output network.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

section ArcWidth

variable (res power : ℕ) (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg)

/-- Emit the width of the output arc `arc`, reading the widths of input arcs from `inReg` and the
selected payload words from `payReg`. A padding arc gets the constant `0`. The slot `idx` of the
supply wire `e` of a motif `m` gets the AB total, the AB demand and the grid copy count of `m`, the
packed width of `e` and its balanced piece `idx`. The result is the last register and the
extended program. -/
def emitArcWidth : ℕ × List CompactReg :=
  match step.outputNumbering.edges.symm arc with
  | .inr _ => emitReg prog (.const 0)
  | .inl ⟨e, m, idx⟩ =>
    let b := step.emitMotifBatch res power (fun _ : Fin 1 => m) inReg prog
    let rSup := emitReg b.prog (.linear (b.cop 0) power (payReg m e))
    emitReg rSup.2 (.balanced rSup.1 (keptCount (2 ^ j) out step.layout e) idx.val)

/-- `emitArcWidth` only appends to the program. -/
theorem emitArcWidth_prefix :
    prog <+: (step.emitArcWidth res power arc inReg payReg prog).2 := by
  unfold emitArcWidth
  split
  · exact emitReg_prefix ..
  · exact ((step.emitMotifBatch_prefix ..).trans (emitReg_prefix ..)).trans (emitReg_prefix ..)

/-- The register returned by `emitArcWidth` is in bounds. -/
theorem emitArcWidth_lt :
    (step.emitArcWidth res power arc inReg payReg prog).1 <
      (step.emitArcWidth res power arc inReg payReg prog).2.length := by
  unfold emitArcWidth
  split <;> exact emitReg_lt ..

/-- `emitArcWidth` appends at most five registers. -/
theorem emitArcWidth_length_le :
    (step.emitArcWidth res power arc inReg payReg prog).2.length ≤ prog.length + 5 := by
  unfold emitArcWidth
  split
  · simp [emitReg]
  · simp only [emitReg, List.length_append, List.length_singleton, step.emitMotifBatch_length]
    omega

/-- The instructions of `emitArcWidth` are bounded. The premises on registers and on `keptCount`
are only required at a retained slot of the supply wire `e` of a motif `m`. -/
theorem emitArcWidth_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hab : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      ∀ k, inReg (step.motifAbArc m k) ≤ M)
    (hcd : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      inReg (step.motifArc m) ≤ M)
    (hpay : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ → payReg m e ≤ M)
    (hkept : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      keptCount (2 ^ j) out step.layout e ≤ M)
    (hL : quarter (2 ^ j) ≤ L)
    (hM : max (prog.length + 3) (max (3 * quarter (2 ^ j)) (max (power * res) power)) ≤ M) :
    ∀ g ∈ (step.emitArcWidth res power arc inReg payReg prog).2, g.Bounded M L B_bits := by
  unfold emitArcWidth
  split
  · exact emitReg_bounded hp (Nat.zero_le _)
  · rename_i e m idx hs
    simp only [max_le_iff] at hM
    obtain ⟨hlen, hq, hpr, hpow⟩ := hM
    obtain ⟨hb, -, -, hcop⟩ := step.emitMotifBatch_bounded res power (fun _ : Fin 1 => m) inReg
      prog hp (fun _ => hab e m idx hs) (fun _ => hcd e m idx hs) hL
      (max_le hlen (max_le hq hpr))
    have hblen := step.emitMotifBatch_length res power (fun _ : Fin 1 => m) inReg prog
    exact emitReg_bounded (emitReg_bounded hb ⟨hcop 0, hpow, hpay e m idx hs⟩)
      ⟨by simp only [emitReg]; omega, hkept e m idx hs, idx.isLt.le.trans (hkept e m idx hs)⟩

end ArcWidth

/-- If, at a retained slot of the supply wire `e` of a motif `m`, `inReg` holds the widths of the
AB and CD arcs of `m`, each at most `Wmax`, and `payReg m e` holds the selected payload word of `m`
at `e`, at most `WordMax`, and if `quarter (2 ^ j) * Wmax` and the supply-width bound
`(Wmax + 1) * S.power + WordMax` are at most `bound`, the register returned by `emitArcWidth` holds
the width of `arc` in the output network. -/
theorem emitArcWidth_sound {K : Type*} [CommSemiring K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hinAb : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      ∀ k, RegHolds bound halo prog (inReg (step.motifAbArc m k))
        (N.width (step.motifAbArc m k)) ∧ N.width (step.motifAbArc m k) ≤ Wmax)
    (hinCd : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      RegHolds bound halo prog (inReg (step.motifArc m)) (N.width (step.motifArc m)) ∧
        N.width (step.motifArc m) ≤ Wmax)
    (hpay : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      RegHolds bound halo prog (payReg m e) ((grid.choice m).val e).val ∧
        ((grid.choice m).val e).val ≤ WordMax)
    (hab : quarter (2 ^ j) * Wmax ≤ bound)
    (hbd : (Wmax + 1) * S.power + WordMax ≤ bound) :
    let w := step.emitArcWidth S.resolution S.power arc inReg payReg prog
    RegHolds bound halo w.2 w.1 ((step.outputNumbering.network term.network).width arc) := by
  change RegHolds bound halo _ _
    (step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm arc))
  unfold emitArcWidth
  split
  · rename_i hs
    rw [hs]
    exact .emitReg_const (Nat.zero_le _)
  · rename_i e m idx hs
    rw [hs]
    set b := step.emitMotifBatch S.resolution S.power (fun _ : Fin 1 => m) inReg prog
    have hP := hpay e m idx hs
    have hsup := step.term_width_le S N term horder grid (step.motifBounds S.resolution S.power N m
      (fun k => (hinAb e m idx hs k).2) (hinCd e m idx hs).2).copies hP.2
    have hcop : RegHolds bound halo b.prog (b.cop 0) ((runCompactRegs bound halo b.prog).getD
        (b.cop 0) 0) := ⟨emitFinRegs_lt _ _ 0, rfl⟩
    have hval : (runCompactRegs bound halo b.prog).getD (b.cop 0) 0 * S.power +
        ((grid.choice m).val e).val = term.width m e :=
      (step.term_width_eq_batch S N term horder grid (fun _ : Fin 1 => m) inReg
        (fun _ => hinAb e m idx hs) (fun _ => hinCd e m idx hs) (fun hpos => max_le hab
          ((Nat.le_mul_of_pos_right _ hpos).trans ((Nat.le_add_right ..).trans hbd))) 0 e).symm
    have hlin := RegHolds.emitReg_linear hcop (hP.1.mono (step.emitMotifBatch_prefix ..))
      (hval.trans_le (hsup.trans hbd))
    rw [hval] at hlin
    exact RegHolds.emitReg_balanced hlin

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

end
