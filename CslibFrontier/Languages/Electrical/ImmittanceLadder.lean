/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ImmittanceReciprocal
public import CslibFrontier.Languages.Electrical.SeriesBranchBounds

/-!
# Ladders of declared impedances and admittances: attenuation and output impedance on a band

A supply rail often reaches a sensitive pin through a **ladder**: series elements (ferrite beads,
inductors, traces) alternating with shunt elements (decoupling capacitors, loads). When the parts
are known only by ranges (tolerance boxes of element values, a bead's impedance table or a
declared bead model), each element's value at a frequency lies in a rectangle of the complex
plane, and this file certifies, for every value in these rectangles and every frequency of a
band, that the output voltage is at most `γ` times the input voltage plus `ζ` times the current
drawn at the output.

## The ladder

A rung (`Cslib.Electrical.Rung`) is a series impedance `z` or a shunt admittance `y`. With the
voltage `v` at a port and the current `i` flowing through it toward the output, a series rung
gives `i₀ = i₁`, `v₀ = v₁ + z i₁`, and a shunt rung gives `v₀ = v₁`, `i₀ = i₁ + y v₁`
(`Rung.Rel`). A ladder is a list of rungs, read from the input, and `LadderRel` joins the rungs at
common ports. The input phasors are then the product of the rungs' transmission matrices applied
to the output phasors (`LadderRel.mulVec`):

  `(v₀, i₀) = T (v₁, i₁)`, `T = [[A, B], [C, D]] = Π_k T_k`,

with `T_k = [[1, z], [0, 1]]` for a series rung and `[[1, 0], [y, 1]]` for a shunt rung
(`Rung.abcd`). This is the convention `(V₁, I₁) = M (V₂, -I₂)` of
`Cslib.Electrical.TwoPort.SatisfiesABCD` with `i₁ = -I₂` the current leaving the output. A load at
the output is a final shunt rung, and `i₁` is then any current drawn besides it (for example the
current of a converter's reference pin).

## The check

The first row gives `v₀ = A v₁ + B i₁`. If `γ² ‖A‖² ≥ 1` and `ζ² ‖A‖² ≥ ‖B‖²` with `γ, ζ ≥ 0`,
then `‖A‖ > 0` and

  `‖v₁‖ ≤ γ ‖v₀‖ + ζ ‖i₁‖`

(`Cslib.Electrical.norm_le_of_ladder`): `γ` bounds the open-output voltage gain and `ζ` the output
impedance seen from the output with the input held. No division appears, so the bound needs no
case on `A`.

The elements are given by `ImmittanceBounds` (impedance bounds for a series rung, admittance
bounds for a shunt rung), such as `RLCBox.impedanceBounds` of
`CslibFrontier.Languages.Electrical.SeriesBranchBounds` and its reciprocal, or the declared bead
core `RLBox.parallelAdmittanceBounds` below. Their rectangles (`ImmittanceBounds.box?` of
`CslibFrontier.Languages.Electrical.ImmittanceReciprocal`) give box matrices, whose rounded
interval product `ComplexBox.chain` of
`CslibFrontier.Foundations.Analysis.Complex.RationalBox` encloses `T`; `ladderOk` checks the two
inequalities against `ComplexBox.normSqLo` of the box of `A` and `ComplexBox.normSqHi` of the box
of `B`, by rational arithmetic (`norm_le_of_ladderOk`).
`ladderBandCheck` covers a band by pieces (`norm_le_of_ladderBandCheck`).

Interval arithmetic forgets that an element appears in several entries of `T`, so the enclosure
is wider than the exact range and a **rejection is inconclusive**; narrower pieces tighten it.
The bound on `ζ` is the loosest: `A` and `B` grow together, and their boxes do not see it. In the
synthetic two-section example at the end of this file the check gives `60 dB` of attenuation and
`ζ = 7 Ω` for every value of the declared component ranges.

## Reciprocals

A shunt capacitor is known by its impedance and a bead core by its admittance, so one of them is
inverted, by the reactance-dominated reciprocal `ImmittanceBounds.invReactive` of
`CslibFrontier.Languages.Electrical.ImmittanceReciprocal`, which keeps the width of the
reactance's range away from self-resonance.

## A declared ferrite-bead model

A bead without a part number can be declared as a series resistance `R_s` with an inductor `L` in
parallel with a resistance `R_p`. The admittance of the parallel part is
`1 / R_p + 1 / (L s)` (`Cslib.Electrical.parallelRLAdmittance`); at `s = i ω` its real part is
`1 / R_p` and its imaginary part `-1 / (ω L)`, monotone in each value, so on a band with
`lo > 0` and for every value of an `RLBox` with positive lower ends it lies in
`RLBox.parallelAdmittanceBounds` (`RLBox.parallelAdmittance_holds`). The bead is then the two
series rungs `R_s` (an `RLBox` with `L = 0`) and the reciprocal of that admittance
(`ImmittanceBounds.Holds.invReactive`). The model is an assumption about the part, stated by its
box; it is not derived from data.

## Main definitions

* `Cslib.Electrical.Rung`, `Rung.Rel`, `Rung.abcd`, `Rung.Holds`, `Cslib.Electrical.LadderRel`.
* `Cslib.Electrical.Rung.box?`, `Cslib.Electrical.Rung.boxes?`.
* `Cslib.Electrical.ladderOk`, `Cslib.Electrical.ladderBandCheck`.
* `Cslib.Electrical.parallelRLAdmittance`, `Cslib.Electrical.RLBox.parallelAdmittanceBounds`.

## Main results

* `Cslib.Electrical.LadderRel.mulVec`: the ladder's phasors and the product of the rungs'
  transmission matrices.
* `Cslib.Electrical.norm_le_of_ladder`, `Cslib.Electrical.norm_le_of_ladderOk`,
  `Cslib.Electrical.norm_le_of_ladderBandCheck`: the gain and output-impedance bound.
* `Cslib.Electrical.RLBox.parallelAdmittance_holds`: the declared bead core on a band.

The proofs do not follow a source.
-/

public section

open Complex Set Matrix

namespace Cslib.Electrical

open Cslib.LinearAlgebra

/-! ### Rungs and ladders -/

/-- **A rung of a ladder**: a series element of impedance `z` from the input to the output node,
or a shunt element of admittance `y` from the node to the ground. -/
inductive Rung (α : Type*) where
  /-- A series element of impedance `z`. -/
  | series (z : α)
  /-- A shunt element of admittance `y`. -/
  | shunt (y : α)
  deriving DecidableEq, Repr

namespace Rung

/-- **The phasors of a rung**: `(v₀, i₀)` at the input port and `(v₁, i₁)` at the output port,
with both currents flowing toward the output. -/
@[expose] def Rel : Rung ℂ → ℂ → ℂ → ℂ → ℂ → Prop
  | series z, v₀, i₀, v₁, i₁ => i₀ = i₁ ∧ v₀ = v₁ + z * i₁
  | shunt y, v₀, i₀, v₁, i₁ => v₀ = v₁ ∧ i₀ = i₁ + y * v₁

/-- **The transmission matrix of a rung**: `[[1, z], [0, 1]]` or `[[1, 0], [y, 1]]`. -/
@[expose] def abcd : Rung ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | series z => !![1, z; 0, 1]
  | shunt y => !![1, 0; y, 1]

/-- The phasors of a rung are related by its transmission matrix. -/
theorem Rel.mulVec {r : Rung ℂ} {v₀ i₀ v₁ i₁ : ℂ} (h : r.Rel v₀ i₀ v₁ i₁) :
    ![v₀, i₀] = r.abcd *ᵥ ![v₁, i₁] := by
  cases r with
  | series z =>
    obtain ⟨rfl, rfl⟩ := h
    ext j; fin_cases j <;> simp [abcd, mul_comm]
  | shunt y =>
    obtain ⟨rfl, rfl⟩ := h
    ext j; fin_cases j <;> simp [abcd, add_comm, mul_comm]

/-- **A rung meets its bounds**: the same kind of rung, and its value satisfies the bounds. -/
@[expose] def Holds : Rung ImmittanceBounds → Rung ℂ → Prop
  | series E, series z => E.Holds z
  | shunt E, shunt y => E.Holds y
  | _, _ => False

/-- **A rung lies in a rung of boxes**: the same kind of rung, and its value lies in the box. -/
@[expose] def BoxMem : Rung ComplexBox → Rung ℂ → Prop
  | series b, series z => b.Mem z
  | shunt b, shunt y => b.Mem y
  | _, _ => False

/-- **The box matrix of a rung**: `[[1, b], [0, 1]]` or `[[1, 0], [b, 1]]`. -/
@[expose] def boxMatrix : Rung ComplexBox → Matrix (Fin 2) (Fin 2) ComplexBox
  | series b => !![1, b; 0, 1]
  | shunt b => !![1, 0; b, 1]

/-- The transmission matrix of a rung lies in its box matrix. -/
theorem BoxMem.memMatrix {b : Rung ComplexBox} {r : Rung ℂ} (h : BoxMem b r) :
    ComplexBox.MemMatrix b.boxMatrix r.abcd := by
  cases b <;> cases r <;> simp only [BoxMem] at h <;>
    intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [boxMatrix, abcd, h, ComplexBox.mem_one, ComplexBox.mem_zero]

end Rung

/-- **The phasors of a ladder**: `(v₀, i₀)` at the input and `(v₁, i₁)` at the output of the
rungs, read from the input, joined at common ports. -/
@[expose] def LadderRel : List (Rung ℂ) → ℂ → ℂ → ℂ → ℂ → Prop
  | [], v₀, i₀, v₁, i₁ => v₀ = v₁ ∧ i₀ = i₁
  | r :: rs, v₀, i₀, v₁, i₁ => ∃ v i, r.Rel v₀ i₀ v i ∧ LadderRel rs v i v₁ i₁

/-- **The ladder's phasors and its transmission matrix**: the input phasors are the product of
the rungs' transmission matrices applied to the output phasors. -/
theorem LadderRel.mulVec : ∀ {rs : List (Rung ℂ)} {v₀ i₀ v₁ i₁ : ℂ},
    LadderRel rs v₀ i₀ v₁ i₁ → ![v₀, i₀] = (rs.map Rung.abcd).prod *ᵥ ![v₁, i₁]
  | [], _, _, _, _, ⟨rfl, rfl⟩ => by simp
  | _ :: _, _, _, _, _, ⟨_, _, hr, hL⟩ => by
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← LadderRel.mulVec hL]
    exact hr.mulVec

/-! ### Rungs of boxes -/

/-- The rung of boxes of a rung of bounds, when the bounds give a rectangle. -/
@[expose] def Rung.box? : Rung ImmittanceBounds → Option (Rung ComplexBox)
  | .series E => E.box?.map .series
  | .shunt E => E.box?.map .shunt

/-- The rungs of boxes of a list of rungs of bounds, when every rung gives a rectangle. -/
@[expose] def Rung.boxes? : List (Rung ImmittanceBounds) → Option (List (Rung ComplexBox))
  | [] => some []
  | E :: Es =>
    match E.box?, boxes? Es with
    | some b, some bs => some (b :: bs)
    | _, _ => none

private theorem Rung.boxMem_of_box? {E : Rung ImmittanceBounds} {r : Rung ℂ} (h : E.Holds r)
    {b : Rung ComplexBox} (hb : E.box? = some b) : b.BoxMem r := by
  cases E <;> cases r <;> simp only [Rung.Holds] at h <;>
    simp only [Rung.box?, Option.map_eq_some_iff] at hb <;> obtain ⟨c, hc, rfl⟩ := hb <;>
    exact h.mem_of_box? hc

private theorem Rung.forall₂_boxMem {Es : List (Rung ImmittanceBounds)} {rs : List (Rung ℂ)}
    (h : List.Forall₂ Rung.Holds Es rs) :
    ∀ {bs : List (Rung ComplexBox)}, Rung.boxes? Es = some bs → List.Forall₂ Rung.BoxMem bs rs := by
  induction h with
  | nil => intro bs hbs; cases hbs; exact .nil
  | @cons E r Es rs hEr _ ih =>
    intro bs hbs
    simp only [Rung.boxes?] at hbs
    rcases hb : E.box? with _ | b <;> rcases hbs' : Rung.boxes? Es with _ | bs' <;>
      simp only [hb, hbs', reduceCtorEq, Option.some.injEq] at hbs
    subst hbs
    exact .cons (Rung.boxMem_of_box? hEr hb) (ih hbs')

/-! ### The gain and output-impedance bound -/

/-- **The bound from the first row of the transmission matrix**: if `v₀ = A v₁ + B i₁`,
`γ, ζ ≥ 0`, `a ≤ ‖A‖²`, `‖B‖² ≤ b`, `1 ≤ γ² a` and `b ≤ ζ² a`, then
`‖v₁‖ ≤ γ ‖v₀‖ + ζ ‖i₁‖`. -/
theorem norm_le_of_ladder {A B v₀ v₁ i₁ : ℂ} (hv : v₀ = A * v₁ + B * i₁) {γ ζ a b : ℝ}
    (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ) (ha : a ≤ ‖A‖ ^ 2) (hb : ‖B‖ ^ 2 ≤ b) (h1 : 1 ≤ γ ^ 2 * a)
    (h2 : b ≤ ζ ^ 2 * a) : ‖v₁‖ ≤ γ * ‖v₀‖ + ζ * ‖i₁‖ := by
  have hA := norm_nonneg A
  have hγA : 1 ≤ γ * ‖A‖ := by
    by_contra hc
    nlinarith [mul_nonneg hγ hA, mul_le_mul_of_nonneg_left ha (sq_nonneg γ)]
  have hA0 : 0 < ‖A‖ := by nlinarith
  have hB : ‖B‖ ≤ ζ * ‖A‖ := by
    by_contra hc
    nlinarith [mul_nonneg hζ hA, mul_le_mul_of_nonneg_left ha (sq_nonneg ζ), norm_nonneg B]
  have hAv : ‖A‖ * ‖v₁‖ ≤ ‖v₀‖ + ‖B‖ * ‖i₁‖ := by
    rw [← norm_mul, ← norm_mul, show A * v₁ = v₀ - B * i₁ by rw [hv]; ring]
    exact norm_sub_le _ _
  refine le_of_mul_le_mul_left ?_ hA0
  nlinarith [mul_le_mul_of_nonneg_right hγA (norm_nonneg v₀),
    mul_le_mul_of_nonneg_right hB (norm_nonneg i₁)]

/-- **The ladder check**: the rungs' bounds give rectangles, `γ, ζ ≥ 0`, and with `[[A, B], …]`
the rounded interval product of the rungs' box matrices (`ComplexBox.chain` at about `p`
significant bits), `1 ≤ γ² normSqLo A` and `normSqHi B ≤ ζ² normSqLo A`. -/
@[expose] def ladderOk (p : ℕ) (γ ζ : ℚ) (Es : List (Rung ImmittanceBounds)) : Bool :=
  match Rung.boxes? Es with
  | some bs =>
    let T := ComplexBox.chain p (bs.map Rung.boxMatrix)
    decide (0 ≤ γ) && decide (0 ≤ ζ) && decide (1 ≤ γ ^ 2 * (T 0 0).normSqLo) &&
      decide ((T 0 1).normSqHi ≤ ζ ^ 2 * (T 0 0).normSqLo)
  | none => false

/-- **The ladder check is sound**: if every rung meets its bounds and `ladderOk` accepts, then
every phasor solution of the ladder has `‖v₁‖ ≤ γ ‖v₀‖ + ζ ‖i₁‖`. -/
theorem norm_le_of_ladderOk {p : ℕ} {γ ζ : ℚ} {Es : List (Rung ImmittanceBounds)}
    (h : ladderOk p γ ζ Es = true) {rs : List (Rung ℂ)} (hE : List.Forall₂ Rung.Holds Es rs)
    {v₀ i₀ v₁ i₁ : ℂ} (hL : LadderRel rs v₀ i₀ v₁ i₁) : ‖v₁‖ ≤ γ * ‖v₀‖ + ζ * ‖i₁‖ := by
  unfold ladderOk at h
  rcases hbs : Rung.boxes? Es with _ | bs
  · simp [hbs] at h
  simp only [hbs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hγ, hζ⟩, h1⟩, h2⟩ := h
  have hM : ComplexBox.MemMatrix (ComplexBox.chain p (bs.map Rung.boxMatrix))
      (rs.map Rung.abcd).prod :=
    ComplexBox.memMatrix_chain p (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      ((Rung.forall₂_boxMem hE hbs).imp fun _ _ h => h.memMatrix)))
  have hv := congrFun hL.mulVec 0
  simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_one] at hv
  exact norm_le_of_ladder hv (by exact_mod_cast hγ) (by exact_mod_cast hζ)
    (hM 0 0).normSq_mem.1 (hM 0 1).normSq_mem.2 (by exact_mod_cast h1) (by exact_mod_cast h2)

/-! ### Band checks -/

/-- **A piece of a ladder band certificate**: the band `[lo, hi]`. -/
structure LadderPiece where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  deriving DecidableEq, Repr

/-- The band of a piece. -/
@[expose] def LadderPiece.band (q : LadderPiece) : FreqBand := ⟨q.lo, some q.hi⟩

/-- **The band check of a ladder** on `[lo, hi]`: the pieces cover the band, and on each piece
`0 < lo` and `ladderOk` accepts the rungs' bounds `bounds` of the piece's band. -/
@[expose] def ladderBandCheck (p : ℕ) (bounds : FreqBand → List (Rung ImmittanceBounds))
    (γ ζ lo hi : ℚ) (ps : List LadderPiece) : Bool :=
  piecesCover LadderPiece.lo LadderPiece.hi ps lo hi &&
    ps.all fun q => decide (0 < q.lo) && ladderOk p γ ζ (bounds q.band)

/-- **The gain and output impedance of a ladder on a band.** Let `rungs f` be the ladder's rungs
at the frequency `f`, meeting the bounds `bounds q.band` at every frequency of every certificate
piece `q` (the check makes `0 < q.lo`, so this premise may assume it). If the band check accepts,
then at every `f ∈ [lo, hi]` every phasor solution of the ladder has
`‖v₁‖ ≤ γ ‖v₀‖ + ζ ‖i₁‖`. -/
theorem norm_le_of_ladderBandCheck {p : ℕ} {bounds : FreqBand → List (Rung ImmittanceBounds)}
    {γ ζ lo hi : ℚ} {ps : List LadderPiece} (h : ladderBandCheck p bounds γ ζ lo hi ps = true)
    {rungs : ℝ → List (Rung ℂ)}
    (hE : ∀ q ∈ ps, 0 < q.lo → ∀ f : ℝ, 0 ≤ f → q.band.Mem f →
      List.Forall₂ Rung.Holds (bounds q.band) (rungs f))
    {f : ℝ} (hlo : (lo : ℝ) ≤ f) (hhi : f ≤ hi) {v₀ i₀ v₁ i₁ : ℂ}
    (hL : LadderRel (rungs f) v₀ i₀ v₁ i₁) : ‖v₁‖ ≤ γ * ‖v₀‖ + ζ * ‖i₁‖ := by
  simp only [ladderBandCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcov, hps⟩ := h
  obtain ⟨q, hq, hqlo, hqhi⟩ := exists_mem_of_piecesCover hcov hlo hhi
  obtain ⟨hq0, hok⟩ := hps q hq
  have hf0 : 0 ≤ f := (by exact_mod_cast hq0.le : (0 : ℝ) ≤ q.lo).trans hqlo
  have hfm : q.band.Mem f := FreqBand.mem_of_nonneg hf0 hqlo fun b hb => by
    obtain rfl := Option.mem_some_iff.1 hb
    exact hqhi
  exact norm_le_of_ladderOk hok (hE q hq hq0 f hf0 hfm) hL

/-! ### A declared ferrite-bead core: a resistor in parallel with an inductor -/

/-- **The admittance of a resistor `R` in parallel with an inductor `L`** at `s`:
`1 / R + 1 / (L s)`. -/
@[expose] noncomputable def parallelRLAdmittance (R L : ℝ) (s : ℂ) : ℂ :=
  (R : ℂ)⁻¹ + ((L : ℂ) * s)⁻¹

namespace RLBox

/-- **The admittance bounds of a parallel R–L element** on the band `B` (with `0 < B.lo`), for a
box with `0 < R₁` and `0 < L₁`: conductance in `[1 / R₂, 1 / R₁]`, susceptance
`-1 / (ω L)` in `[-1 / (lo L₁), -1 / (hi L₂)]` (or `≤ 0` without an upper edge), and modulus
between the rounded square roots of the sums of the squared nearest and farthest bounds. -/
@[expose] def parallelAdmittanceBounds (P : RLBox) (B : FreqBand) : ImmittanceBounds where
  reLo := some (1 / P.R₂)
  reHi := some (1 / P.R₁)
  imLo := some (-(1 / (B.lo * P.L₁)))
  imHi := some (-(B.hi.elim 0 fun h => 1 / (h * P.L₂)))
  absLo := some (sqrtBelow ((1 / P.R₂) ^ 2 + (B.hi.elim 0 fun h => 1 / (h * P.L₂)) ^ 2))
  absHi := some (sqrtAbove ((1 / P.R₁) ^ 2 + (1 / (B.lo * P.L₁)) ^ 2))

private theorem parallelRLAdmittance_mul_I (R L ω : ℝ) :
    parallelRLAdmittance R L (ω * I) = ⟨1 / R, -(1 / (L * ω))⟩ := by
  apply Complex.ext <;>
    simp [parallelRLAdmittance, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

/-- **The parallel R–L bounds hold**: for every element value of a box with `0 < R₁` and `0 < L₁`
and every `ω > 0` of a band with `0 < B.lo`, the admittance `1 / R + 1 / (i ω L)` satisfies
`P.parallelAdmittanceBounds B`. -/
theorem parallelAdmittance_holds {P : RLBox} (hR : 0 < P.R₁) (hL : 0 < P.L₁) {B : FreqBand}
    (hB : 0 < B.lo) {R L : ℝ} (hm : P.Mem R L) {ω : ℝ} (h0 : 0 < ω) (hω : B.Mem ω) :
    (P.parallelAdmittanceBounds B).Holds (parallelRLAdmittance R L (ω * I)) := by
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := hm
  obtain ⟨hlo, hhi⟩ := hω
  rw [abs_of_pos h0] at hlo hhi
  have hR' : (0 : ℝ) < P.R₁ := by exact_mod_cast hR
  have hL' : (0 : ℝ) < P.L₁ := by exact_mod_cast hL
  have hB' : (0 : ℝ) < B.lo := by exact_mod_cast hB
  have hRp : 0 < R := hR'.trans_le hR1
  have hLp : 0 < L := hL'.trans_le hL1
  have hLω' : 0 < L * ω := mul_pos hLp h0
  have hLω : (B.lo : ℝ) * P.L₁ ≤ L * ω := by nlinarith
  have hLω0 : 0 < (B.lo : ℝ) * P.L₁ := mul_pos hB' hL'
  -- the susceptance magnitude `1 / (ω L)` is at least the bound from the upper edge
  have hgap : (0 : ℝ) ≤ ((B.hi.elim 0 fun h => 1 / (h * P.L₂) : ℚ) : ℝ) ∧
      ((B.hi.elim 0 fun h => 1 / (h * P.L₂) : ℚ) : ℝ) ≤ 1 / (L * ω) := by
    cases hh : B.hi with
    | none => simp only [Option.elim_none, Rat.cast_zero]; exact ⟨le_rfl, (one_div_pos.2 hLω').le⟩
    | some h =>
      have hωh := hhi h hh
      simp only [Option.elim_some, Rat.cast_div, Rat.cast_one, Rat.cast_mul]
      have hL2 : (0 : ℝ) < P.L₂ := hLp.trans_le hL2
      exact ⟨one_div_nonneg.2 (mul_nonneg (h0.le.trans hωh) hL2.le),
        one_div_le_one_div_of_le hLω' (by nlinarith)⟩
  have hre1 : ((1 / P.R₂ : ℚ) : ℝ) ≤ 1 / R := by
    push_cast; exact one_div_le_one_div_of_le hRp hR2
  have hre2 : 1 / R ≤ ((1 / P.R₁ : ℚ) : ℝ) := by
    push_cast; exact one_div_le_one_div_of_le hR' hR1
  have him : 1 / (L * ω) ≤ ((1 / (B.lo * P.L₁) : ℚ) : ℝ) := by
    push_cast; exact one_div_le_one_div_of_le hLω0 hLω
  have hnorm : ‖(⟨1 / R, -(1 / (L * ω))⟩ : ℂ)‖ ^ 2 = (1 / R) ^ 2 + (1 / (L * ω)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hR0 : (0 : ℝ) ≤ ((1 / P.R₂ : ℚ) : ℝ) := by
    have : (0 : ℝ) < P.R₂ := hR'.trans_le (hR1.trans hR2)
    push_cast; exact one_div_nonneg.2 this.le
  rw [parallelRLAdmittance_mul_I]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_⟩ <;> cases ha
  · exact hre1
  · exact hre2
  · push_cast at him ⊢; linarith
  · push_cast at hgap ⊢; linarith [hgap.2]
  · refine sqrtBelow_le (norm_nonneg _) ?_
    rw [hnorm]; push_cast at hre1 hgap hR0 ⊢
    nlinarith [hgap.1, hgap.2]
  · refine le_sqrtAbove (norm_nonneg _) ?_
    rw [hnorm]; push_cast at hre2 him ⊢
    have := (one_div_pos.2 hRp).le
    have := (one_div_pos.2 hLω').le
    nlinarith

end RLBox

/-! ### Example: two bead–capacitor sections -/

/-- A synthetic bead's DC resistance, `50–150 mΩ`. -/
private def demoDCR : RLBox := ⟨1 / 20, 3 / 20, 0, 0⟩

/-- A synthetic declared bead core: `R_p ∈ [400, 600] Ω` in parallel with `L ∈ [0.8, 1.2] µH`. -/
private def demoCore : RLBox := ⟨400, 600, 8 / 10000000, 12 / 10000000⟩

/-- A synthetic capacitor: ESR `2–10 mΩ`, ESL `0.5–1 nH`, `0.8–1.2 µF`. -/
private def demoCap : RLCBox :=
  ⟨⟨1 / 500, 1 / 100, 5 / 10000000000, 1 / 1000000000⟩, 8 / 10000000, 12 / 10000000⟩

/-- The bounds of one section on a band of angular frequencies: the bead (DC resistance, then
the reciprocal of the core's admittance) and the capacitor's admittance. -/
private def demoSection (B : FreqBand) : List (Rung ImmittanceBounds) :=
  [.series (demoDCR.impedanceBounds B), .series (demoCore.parallelAdmittanceBounds B).invReactive,
    .shunt (demoCap.impedanceBounds B).invReactive]

/-- Eight pieces of width `10⁶ rad/s` from `10⁷ rad/s`. -/
private def demoPieces : List LadderPiece :=
  (List.range 8).map fun k => ⟨10 ^ 7 + 10 ^ 6 * k, 10 ^ 7 + 10 ^ 6 * (k + 1)⟩

/-- The rungs of one section at `ω`. -/
private noncomputable def demoRungs (Rs Rp L R Lc C ω : ℝ) : List (Rung ℂ) :=
  [.series (seriesRLImpedance Rs 0 (ω * I)), .series (parallelRLAdmittance Rp L (ω * I))⁻¹,
    .shunt (seriesRLCImpedance R Lc C (ω * I))⁻¹]

private theorem demo_holds {Rs Rp L R Lc C : ℝ} (hs : demoDCR.Mem Rs 0) (hp : demoCore.Mem Rp L)
    (hc : demoCap.Mem R Lc C) {B : FreqBand} (hB : 0 < B.lo) {ω : ℝ} (h0 : 0 ≤ ω)
    (hω : B.Mem ω) : List.Forall₂ Rung.Holds (demoSection B) (demoRungs Rs Rp L R Lc C ω) := by
  have hω0 : 0 < ω := (by exact_mod_cast hB : (0 : ℝ) < B.lo).trans_le (abs_of_nonneg h0 ▸ hω.1)
  simp only [demoSection, demoRungs, List.forall₂_cons, List.Forall₂.nil, and_true, Rung.Holds]
  exact ⟨RLBox.impedance_holds (by decide +kernel) hB.le hs h0 hω,
    (RLBox.parallelAdmittance_holds (by decide +kernel) (by decide +kernel) hB hp hω0
      hω).invReactive,
    (RLCBox.impedance_holds (by decide +kernel) hc hω0 hω).invReactive⟩

/-- Every ladder of two such sections, with each part's values anywhere in its box, has at least
`60 dB` of attenuation from `10⁷` to `1.8 · 10⁷ rad/s`, and an output impedance of at most
`7 Ω` there by this check (the enclosure of `B / A` is loose). -/
private example {Rs Rp L R Lc C Rs' Rp' L' R' Lc' C' ω : ℝ} (hs : demoDCR.Mem Rs 0)
    (hp : demoCore.Mem Rp L) (hc : demoCap.Mem R Lc C) (hs' : demoDCR.Mem Rs' 0)
    (hp' : demoCore.Mem Rp' L') (hc' : demoCap.Mem R' Lc' C') (hlo : 10 ^ 7 ≤ ω)
    (hhi : ω ≤ 18 * 10 ^ 6) {v₀ i₀ v₁ i₁ : ℂ}
    (hL : LadderRel (demoRungs Rs Rp L R Lc C ω ++ demoRungs Rs' Rp' L' R' Lc' C' ω) v₀ i₀ v₁ i₁) :
    ‖v₁‖ ≤ ‖v₀‖ / 1000 + 7 * ‖i₁‖ := by
  have h := norm_le_of_ladderBandCheck (p := 30) (bounds := fun B => demoSection B ++ demoSection B)
    (γ := 1 / 1000) (ζ := 7) (lo := 10 ^ 7) (hi := 18 * 10 ^ 6) (ps := demoPieces)
    (by decide +kernel)
    (rungs := fun ω => demoRungs Rs Rp L R Lc C ω ++ demoRungs Rs' Rp' L' R' Lc' C' ω)
    (fun _ _ hq0 _ hf hfq => List.rel_append (demo_holds hs hp hc hq0 hf hfq)
      (demo_holds hs' hp' hc' hq0 hf hfq)) (by exact_mod_cast hlo) (by exact_mod_cast hhi) hL
  push_cast at h
  linarith

end Cslib.Electrical
