/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkMapRegs

/-!
# Compact padding registers for the local maps of a shrinking step

A compact shrinking leaf computes the widths in the local recipe of a shrinking step with a
register program of `Recipe.CompactReg` instructions (see `CompactShrinkHiddenRegs` and
`CompactShrinkMapRegs`). At an output position, each local map of party `p` and motif `m` reads
its old demand `targetWidth b p`, where `b` is the demand of `m`, and pads it with zeros up to
the grid tape: `gridCopies b` copies of `power` times the grid direction of `b`. Its supply wires
have the packed width `gridCopies b * power` plus the selected payload word. The emitter of this
file reads the AB demand, the grid copy count and the two grid directions of each motif from the
registers of `BinaryLane.ShrinkVertexStep.emitShrinkMapDirRegs`, and appends registers for the
padding of each local map and the packed width of each of its eight supply wires.

The emitter has a `_prefix` and a `_length` lemma (it only appends, and appends a fixed number of
registers), a `_bounded` lemma (its instructions satisfy `CompactReg.Bounded`) and a `_sound`
lemma (its registers hold the intended values when those values fit under the register cap).

## Main definitions

* `BinaryLane.ShrinkVertexStep.emitShrinkMapPadRegs`: for a family of local maps, the padding
  after the demand of each and the packed width of each supply wire of its motif.

## Main results

* `BinaryLane.ShrinkVertexStep.emitShrinkMapPadRegs_sound`: the registers hold the padding
  `gridCopies b * targetWidth (power * gridDirection b) p - targetWidth b p` of each local map
  and the packed supply widths `gridCopies b * power + word`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-! ### Grid bounds -/

/-- If both demands of `b` are at most `W`, the grid copy count of `b`, times the power, is at
most `W` plus the power. -/
private theorem gridCopies_mul_le {b : Demand → ℕ} {W : ℕ} (hb : ∀ e, b e ≤ W) (res power : ℕ) :
    gridCopies b res power * power ≤ W + power := by
  unfold gridCopies WireEnergyGrid.copies
  rw [Nat.add_mul, Nat.one_mul]
  refine Nat.add_le_add_right ?_ _
  refine le_trans ?_ (max_le (hb .ab) (hb .cd))
  rcases Nat.eq_zero_or_pos res with rfl | hres
  · simp
  · exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hres)).trans (Nat.div_mul_le_self ..)

/-- The padded demand `gridCopies b * (power * gridDirection b e)` is at most the larger of
`gridCopies b * power` and `b e + b e`. -/
private theorem gridCopies_mul_direction_le (b : Demand → ℕ) (res power : ℕ) (e : Demand) :
    gridCopies b res power * (power * gridDirection b res power e) ≤
      max (gridCopies b res power * power) (b e + b e) := by
  unfold gridDirection WireEnergyGrid.direction gridCopies
  rw [← Nat.mul_assoc]
  generalize WireEnergyGrid.copies (max (b .ab) (b .cd)) res power * power = t
  rw [Nat.mul_add, Nat.mul_one]
  rcases Nat.lt_or_ge (b e) t with h | h
  · simp [Nat.div_eq_of_lt h]
  · have := Nat.mul_div_le (b e) t
    exact le_max_of_le_right (by omega)

/-! ### Padding registers of the local maps -/

/-- The instruction for the grid tape chunk of a local map of party `p`: `power` times the grid
direction in register `dirAb` (parties A and B) or `dirCd` (parties C and D), plus the zero
register `zeroR`, or the constant `0` at an auxiliary party. -/
private def shrinkChunkReg (power zeroR dirAb dirCd : ℕ) : Party → CompactReg
  | .a | .b => .linear dirAb power zeroR
  | .c | .d => .linear dirCd power zeroR
  | .m | .n => .const 0

/-- The register holding the old demand of a local map of party `p`: `demAb` (parties A and B),
`demCd` (parties C and D) or the zero register `zeroR` (auxiliary parties). -/
private def shrinkDemandWReg (zeroR demAb demCd : ℕ) : Party → ℕ
  | .a | .b => demAb
  | .c | .d => demCd
  | .m | .n => zeroR

/-- The registers emitted for the padding of `mc` local maps, and the extended program. -/
structure ShrinkMapPadRegs (mc : ℕ) where
  /-- The zero padding after the old demand of each local map. -/
  pad : Fin mc → ℕ
  /-- The packed width of each supply wire of the motif of each local map. -/
  supW : Fin mc → Supply → ℕ
  /-- The program after the registers. -/
  prog : List CompactReg

/-- The number of registers `emitShrinkMapPadRegs` appends: the grid tape chunk, the padded
demand and the padding of each local map, and its eight supply widths. -/
@[expose] def shrinkMapPadRegCount (mc : ℕ) : ℕ :=
  3 * mc + mc * 8

section MapPadRegs

variable (power : ℕ) {mc : ℕ} (motif : Fin mc → step.geometry.Motif) (party : Fin mc → Party)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (payReg : step.geometry.Motif → Supply → ℕ)
  (zeroR : ℕ) (dirR : ShrinkMapDirRegs mc) (prog : List CompactReg)

/-- Emit, for each local map `k` of party `party k` and motif `motif k`, the padding after its
old demand and the packed widths of the eight supply wires of its motif. The demands, copy counts
and directions are read from `dirR`, the CD demand from `inReg (motifArc (motif k))`, and the
payload words from `payReg`. The grid tape chunks and the padded demands come first and are not
returned. -/
def emitShrinkMapPadRegs : ShrinkMapPadRegs mc :=
  let r1 := emitFinRegs (fun k : Fin mc =>
    shrinkChunkReg power zeroR (dirR.dirAb k) (dirR.dirCd k) (party k)) prog
  let r2 := emitFinRegs (fun k : Fin mc => .mul (dirR.cop k) (r1.1 k)) r1.2
  let r3 := emitFinRegs (fun k : Fin mc => .sub (r2.1 k)
    (shrinkDemandWReg zeroR (dirR.demAb k) (inReg (step.motifArc (motif k))) (party k))) r2.2
  let r4 := emitFinRegs (fun ks : Fin (mc * 8) =>
    .linear (dirR.cop (finProdFinEquiv.symm ks).1) power
      (payReg (motif (finProdFinEquiv.symm ks).1) (supplyOrder (finProdFinEquiv.symm ks).2))) r3.2
  ⟨r3.1, fun k e => r4.1 (finProdFinEquiv (k, supplyOrder.symm e)), r4.2⟩

/-- `emitShrinkMapPadRegs` only appends to the program. -/
theorem emitShrinkMapPadRegs_prefix :
    prog <+: (step.emitShrinkMapPadRegs power motif party inReg payReg zeroR dirR prog).prog :=
  (((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

/-- `emitShrinkMapPadRegs` appends `shrinkMapPadRegCount mc` registers. -/
theorem emitShrinkMapPadRegs_length :
    (step.emitShrinkMapPadRegs power motif party inReg payReg zeroR dirR prog).prog.length =
      prog.length + shrinkMapPadRegCount mc := by
  simp only [emitShrinkMapPadRegs, shrinkMapPadRegCount, emitFinRegs_length]
  ring

/-- The instructions of `emitShrinkMapPadRegs` are bounded, and so are its padding and supply
width registers. -/
theorem emitShrinkMapPadRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hcd : ∀ k, inReg (step.motifArc (motif k)) ≤ M) (hpay : ∀ k e, payReg (motif k) e ≤ M)
    (hzero : zeroR ≤ M) (hdemAb : ∀ k, dirR.demAb k ≤ M) (hcop : ∀ k, dirR.cop k ≤ M)
    (hdirAb : ∀ k, dirR.dirAb k ≤ M) (hdirCd : ∀ k, dirR.dirCd k ≤ M)
    (hM : max (prog.length + shrinkMapPadRegCount mc) power ≤ M) :
    let padR := step.emitShrinkMapPadRegs power motif party inReg payReg zeroR dirR prog
    (∀ g ∈ padR.prog, g.Bounded M L B_bits) ∧ (∀ k, padR.pad k ≤ M) ∧
      ∀ k e, padR.supW k e ≤ M := by
  have hl := (step.emitShrinkMapPadRegs_length power motif party inReg payReg zeroR dirR
    prog).trans_le (le_of_max_le_left hM)
  have hpow := le_of_max_le_right hM
  unfold emitShrinkMapPadRegs at hl ⊢
  extract_lets r1 r2 r3 r4 at hl
  obtain ⟨hl, h4_le⟩ := emitFinRegs_le_of_length_le hl
  obtain ⟨hl, h3_le⟩ := emitFinRegs_le_of_length_le hl
  obtain ⟨hl, h2_le⟩ := emitFinRegs_le_of_length_le hl
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le hl
  refine ⟨?_, h3_le, fun _ _ => h4_le _⟩
  iterate 4 refine emitFinRegs_bounded _ _ ?_ ?_
  · exact hp
  · intro k
    cases party k <;> simp [shrinkChunkReg, CompactReg.Bounded, hdirAb, hdirCd, hzero, hpow]
  · exact fun k => ⟨hcop k, h1_le k⟩
  · intro k
    refine ⟨h2_le k, ?_⟩
    cases party k <;> simp [shrinkDemandWReg, hdemAb, hcd, hzero]
  · exact fun _ => ⟨hcop _, hpow, hpay _ _⟩

end MapPadRegs

/-- The padding registers of `emitShrinkMapPadRegs` hold the padding of each local map, when every
demand is at most `Wmax` and `max (Wmax + power) (Wmax + Wmax) ≤ bound`. -/
private theorem shrinkMapPad_pad_holds (res power : ℕ) {mc : ℕ}
    (motif : Fin mc → step.geometry.Motif) (party : Fin mc → Party)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (zeroR : ℕ) (dirR : ShrinkMapDirRegs mc)
    (b : Fin mc → Demand → ℕ) {bound Wmax : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hzero : RegHolds bound halo prog zeroR 0)
    (hdemAb : ∀ k, RegHolds bound halo prog (dirR.demAb k) (b k .ab))
    (hcd : ∀ k, RegHolds bound halo prog (inReg (step.motifArc (motif k))) (b k .cd))
    (hcop : ∀ k, RegHolds bound halo prog (dirR.cop k) (gridCopies (b k) res power))
    (hdirAb : ∀ k, RegHolds bound halo prog (dirR.dirAb k) (gridDirection (b k) res power .ab))
    (hdirCd : ∀ k, RegHolds bound halo prog (dirR.dirCd k) (gridDirection (b k) res power .cd))
    (hb : ∀ k e, b k e ≤ Wmax) (hbd : max (Wmax + power) (Wmax + Wmax) ≤ bound) :
    let r1 := emitFinRegs (fun k : Fin mc =>
      shrinkChunkReg power zeroR (dirR.dirAb k) (dirR.dirCd k) (party k)) prog
    let r2 := emitFinRegs (fun k : Fin mc => .mul (dirR.cop k) (r1.1 k)) r1.2
    let r3 := emitFinRegs (fun k : Fin mc => .sub (r2.1 k)
      (shrinkDemandWReg zeroR (dirR.demAb k) (inReg (step.motifArc (motif k))) (party k))) r2.2
    ∀ k, RegHolds bound halo r3.2 (r3.1 k)
      (gridCopies (b k) res power *
          targetWidth (fun e => power * gridDirection (b k) res power e) (party k) -
        targetWidth (b k) (party k)) := by
  intro r1 r2 r3
  have hpadded (k) : gridCopies (b k) res power *
      targetWidth (fun e => power * gridDirection (b k) res power e) (party k) ≤ bound := by
    have hc := gridCopies_mul_le (hb k) res power
    have h1 := (le_max_left (Wmax + power) (Wmax + Wmax)).trans hbd
    have h2 := (le_max_right (Wmax + power) (Wmax + Wmax)).trans hbd
    cases party k <;> simp only [targetWidth, Nat.mul_zero, Nat.zero_le]
    all_goals
      refine (gridCopies_mul_direction_le (b k) res power _).trans (max_le (hc.trans h1) ?_)
      have := hb k .ab
      have := hb k .cd
      omega
  have hpos (k) : 0 < gridCopies (b k) res power := Nat.succ_pos _
  have hr1 (k) : RegHolds bound halo r1.2 (r1.1 k)
      (targetWidth (fun e => power * gridDirection (b k) res power e) (party k)) :=
    RegHolds.of_emitFinRegs _ _ (fun k _ hrs => by
      have ab := (hrs _ (hdirAb k).1).trans (hdirAb k).2
      have cd := (hrs _ (hdirCd k).1).trans (hdirCd k).2
      have zero := (hrs _ hzero.1).trans hzero.2
      cases party k <;> simp only [shrinkChunkReg, CompactReg.evalRaw, targetWidth, ab, cd, zero,
        Nat.add_zero, Nat.mul_comm])
      (fun k => (Nat.le_mul_of_pos_left _ (hpos k)).trans (hpadded k)) k
  have hr2 (k) := RegHolds.emitFinRegs_mul (fun k => (hcop k).mono (emitFinRegs_prefix ..))
    hr1 hpadded k
  have hp2 : prog <+: r2.2 := (emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)
  have hdem (k) : RegHolds bound halo r2.2
      (shrinkDemandWReg zeroR (dirR.demAb k) (inReg (step.motifArc (motif k))) (party k))
      (targetWidth (b k) (party k)) := by
    cases party k
    case a | b => exact (hdemAb k).mono hp2
    case c | d => exact (hcd k).mono hp2
    case m | n => exact hzero.mono hp2
  exact RegHolds.emitFinRegs_sub hr2 hdem

/-- Suppose that, for each local map `k`, the registers of `dirR` hold the AB demand `b k .ab`,
the grid copy count `gridCopies (b k) res power` and the two grid directions of the demand `b k`,
`inReg (motifArc (motif k))` holds its CD demand `b k .cd`, `zeroR` holds `0`, and
`payReg (motif k) e` holds a payload word `word k e`. If every demand is at most `Wmax`, every
payload word is at most `WordMax`, and `Wmax + max (power + WordMax) Wmax ≤ bound`, then the
registers of `emitShrinkMapPadRegs` hold the padding
`gridCopies (b k) res power * targetWidth (power * gridDirection (b k) res power) (party k) -
targetWidth (b k) (party k)` of each local map and the packed width
`gridCopies (b k) res power * power + word k e` of each of its supply wires. -/
theorem emitShrinkMapPadRegs_sound (res power : ℕ) {mc : ℕ}
    (motif : Fin mc → step.geometry.Motif) (party : Fin mc → Party)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (payReg : step.geometry.Motif → Supply → ℕ)
    (zeroR : ℕ) (dirR : ShrinkMapDirRegs mc) (b : Fin mc → Demand → ℕ)
    (word : Fin mc → Supply → ℕ) {bound Wmax WordMax : ℕ} {halo : List Bool}
    {prog : List CompactReg}
    (hzero : RegHolds bound halo prog zeroR 0)
    (hdemAb : ∀ k, RegHolds bound halo prog (dirR.demAb k) (b k .ab))
    (hcd : ∀ k, RegHolds bound halo prog (inReg (step.motifArc (motif k))) (b k .cd))
    (hcop : ∀ k, RegHolds bound halo prog (dirR.cop k) (gridCopies (b k) res power))
    (hdirAb : ∀ k, RegHolds bound halo prog (dirR.dirAb k) (gridDirection (b k) res power .ab))
    (hdirCd : ∀ k, RegHolds bound halo prog (dirR.dirCd k) (gridDirection (b k) res power .cd))
    (hpay : ∀ k e, RegHolds bound halo prog (payReg (motif k) e) (word k e) ∧
      word k e ≤ WordMax)
    (hb : ∀ k e, b k e ≤ Wmax) (hbd : Wmax + max (power + WordMax) Wmax ≤ bound) :
    let padR := step.emitShrinkMapPadRegs power motif party inReg payReg zeroR dirR prog
    (∀ k, RegHolds bound halo padR.prog (padR.pad k)
      (gridCopies (b k) res power *
          targetWidth (fun e => power * gridDirection (b k) res power e) (party k) -
        targetWidth (b k) (party k))) ∧
    ∀ k e, RegHolds bound halo padR.prog (padR.supW k e)
      (gridCopies (b k) res power * power + word k e) := by
  have hpad := step.shrinkMapPad_pad_holds res power motif party inReg zeroR dirR b hzero hdemAb
    hcd hcop hdirAb hdirCd hb (by
      have := le_max_left (power + WordMax) Wmax
      have := le_max_right (power + WordMax) Wmax
      exact max_le (by omega) (by omega))
  unfold emitShrinkMapPadRegs
  extract_lets r1 r2 r3 r4
  have hp3 : prog <+: r3.2 :=
    ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)
  have hsup (k e) : gridCopies (b k) res power * power + word k e ≤ bound := by
    have := gridCopies_mul_le (hb k) res power
    have := (hpay k e).2
    have := le_max_left (power + WordMax) Wmax
    omega
  have hr4 := RegHolds.emitFinRegs_linear (c := fun _ => power)
    (fun ks : Fin (mc * 8) => (hcop (finProdFinEquiv.symm ks).1).mono hp3)
    (fun ks => (hpay (finProdFinEquiv.symm ks).1 (supplyOrder (finProdFinEquiv.symm ks).2)).1.mono
      hp3) (fun _ => hsup _ _)
  refine ⟨fun k => (hpad k).mono (emitFinRegs_prefix ..), fun k e => ?_⟩
  have h := hr4 (finProdFinEquiv (k, supplyOrder.symm e))
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
  exact h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

end
