/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Electrical.TwoPort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Scattering parameters at one frequency: conversions and cascades

Measured or simulated RF data list, at finitely many frequencies, a complex scattering matrix
`S` referenced to an impedance `z0`. This file treats one such point: the entries lie in a field
`K` (the complex numbers for the semantics; the Gaussian rationals, Mathlib's
`QuadraticAlgebra` over the rationals with `i² = -1`, for exact computation on decimal data),
and nothing depends on a model of the device between points.

## The meaning of `S`

All ports share the reference impedance `z0 ≠ 0`. With port voltages `V` and port currents `I`
(each current flowing into its port), the incident and reflected waves are `a = V + z0 I` and
`b = V - z0 I`, and `S` describes the port behaviour `b = S a`
(`Cslib.Electrical.SatisfiesScattering`). For real `z0 > 0`, `a` and `b` are twice the voltage
waves `(V + z0 I) / 2` and `(V - z0 I) / 2` of [Pozar 2012, (4.58)][Pozar2012] and `2 sqrt z0`
times his power waves [Pozar 2012, (4.60)][Pozar2012], so all three give the same `S`. For
complex `z0` they are not power waves, whose reflected wave uses `conj z0`. Since `(a, b)` and
`(V, I)` determine each other when `2 z0 ≠ 0`, a port behaviour has at most one scattering
matrix (`Cslib.Electrical.scattering_ext`). Every conversion below is proved by showing that two
descriptions relate the same voltages and currents, not just by an algebraic identity.

## Impedance and admittance

For an `n`-port with impedance matrix `Z` (`V = Z I`) or admittance matrix `Y` (`I = Y V`):

* `S = (Z - z0 1) (Z + z0 1)⁻¹` when `det (Z + z0 1) ≠ 0`
  (`Cslib.Electrical.scatteringOfImpedance`, `satisfiesScattering_scatteringOfImpedance_iff`);
* `S = (1 - z0 Y) (1 + z0 Y)⁻¹` when `det (1 + z0 Y) ≠ 0`
  (`Cslib.Electrical.scatteringOfAdmittance`, `satisfiesScattering_scatteringOfAdmittance_iff`);
* `Z = z0 (1 + S) (1 - S)⁻¹` when `det (1 - S) ≠ 0`
  (`Cslib.Electrical.impedanceOfScattering`, `eq_impedanceOfScattering_mulVec_iff`),

with the two round trips `impedanceOfScattering_scatteringOfImpedance` and
`scatteringOfImpedance_impedanceOfScattering`.

## Two-ports

For two-ports (`Fin 2`; the engineering index `S₁₁` is `S 0 0`):

* **Transmission (`ABCD`) parameters**, with the current at port 2 taken outward:
  `(V₁, I₁) = M (V₂, -I₂)` (`Cslib.Electrical.TwoPort.SatisfiesABCD`, from
  `CslibFrontier.Languages.Electrical.TwoPort`). The closed forms
  `TwoPort.toABCD` (defined when `S₂₁ ≠ 0`) and `TwoPort.ofABCD` (defined when
  `A + B / z0 + C z0 + D ≠ 0`) describe the same port behaviour
  (`TwoPort.satisfiesABCD_toABCD_iff`, `TwoPort.satisfiesScattering_ofABCD_iff`).
* **Cascade.** `TwoPort.cascade P Q` joins port 2 of the behaviour `P` to port 1 of `Q`. The
  `ABCD` matrix of a cascade is the product (`TwoPort.satisfiesABCD_mul_iff`; both are also from
  `CslibFrontier.Languages.Electrical.TwoPort`), and its scattering
  matrix is the **Redheffer star product** `TwoPort.star A B`, defined when
  `1 - A₂₂ B₁₁ ≠ 0` (`TwoPort.satisfiesScattering_star_iff`). Consequently
  `toABCD (star A B) = toABCD A * toABCD B` and `star A B = ofABCD (toABCD A * toABCD B)`
  (`TwoPort.toABCD_star`, `TwoPort.star_eq_ofABCD_mul`). The star product is associative where
  the three loop factors are nonzero (`TwoPort.star_assoc`).
* **Transfer (`T`) parameters** `(a₁, b₁) = T (b₂, a₂)`, so that the waves leaving one stage
  enter the next and cascading multiplies `T` matrices: `TwoPort.toTransfer` (defined when
  `S₂₁ ≠ 0`), `TwoPort.ofTransfer`, `TwoPort.ofTransfer_toTransfer`, `TwoPort.toTransfer_star`
  and `star A B = ofTransfer (toTransfer A * toTransfer B)` (`TwoPort.star_eq_ofTransfer_mul`).
* **Termination.** A load with reflection coefficient `Γ` on port 2 (`a₂ = Γ b₂`) leaves the
  one-port `b₁ = Γ_in a₁` with `Γ_in = S₁₁ + S₁₂ S₂₁ Γ / (1 - S₂₂ Γ)`
  (`TwoPort.terminate`, `TwoPort.satisfiesScattering_terminate_iff`), a Möbius map in `Γ`. When
  `S₁₂ S₂₁ ≠ 0` it is invertible, and its inverse `TwoPort.deembed` recovers the load from
  `Γ_in` (`TwoPort.deembed_terminate`, `TwoPort.terminate_deembed`).

The closed forms are computable, so on rational data (Gaussian rationals) the cascades and
conversions are checked exactly by the kernel; see `CslibFrontierTests.Scattering`.

## Main definitions

* `Cslib.Electrical.SatisfiesScattering`, `scatteringOfImpedance`, `scatteringOfAdmittance`,
  `impedanceOfScattering`.
* `Cslib.Electrical.TwoPort.toABCD`, `TwoPort.ofABCD`, `TwoPort.toTransfer`,
  `TwoPort.ofTransfer`, `TwoPort.star`, `TwoPort.terminate`, `TwoPort.deembed`.

## Main results

* `Cslib.Electrical.scattering_ext`, `Cslib.Electrical.exists_add_smul_eq_sub_smul_eq`.
* `satisfiesScattering_scatteringOfImpedance_iff`, `satisfiesScattering_scatteringOfAdmittance_iff`,
  `eq_impedanceOfScattering_mulVec_iff` and the round trips.
* `TwoPort.satisfiesABCD_toABCD_iff`, `TwoPort.satisfiesScattering_ofABCD_iff`.
* `TwoPort.satisfiesScattering_star_iff`, `TwoPort.toABCD_star`,
  `TwoPort.star_eq_ofABCD_mul`, `TwoPort.toTransfer_star`, `TwoPort.star_eq_ofTransfer_mul`,
  `TwoPort.star_assoc`.
* `TwoPort.satisfiesScattering_terminate_iff`, `TwoPort.deembed_terminate`,
  `TwoPort.terminate_deembed`, `TwoPort.one_sub_mul_deembed`.

## References

The impedance and `ABCD` conversions are the standard ones:
[D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012][Pozar2012], (4.45) and (4.47) on
p. 181 (with the port impedances normalized to `1`), (4.69) and (4.71) on p. 189, and Table 4.2
on p. 192, which also lists the two-port case of the admittance form and gives `toABCD` and
`ofABCD` entry by entry. In (4.71) the bottom row of the first factor is printed `C₁ C₁`; (4.70a)
just above it gives `C₁ D₁`. The terminated two-port is his
Example 4.7 (p. 197) and (12.3a) (p. 560). The transfer (`T`) parameters, with the convention
`(a₁, b₁) = T (b₂, a₂)` used here, are defined in his Problem 4.29 (pp. 225–226), which leaves
their expression in terms of `S` and their use for cascades as an exercise; `toTransfer`,
`ofTransfer` and `toTransfer_star` are proved here. Pozar does not treat the star product or
de-embedding by a Möbius inverse; the de-embedding is proved here.

The star product is due to R. Redheffer [Redheffer1962]. No locators inside that article are
given, since its text (not openly accessible) has not been checked for this library. Here the
blocks are elements of a field, and associativity (`TwoPort.star_assoc`) is proved here. The
proofs here do not follow a source.
-/

public section

open Matrix

namespace Cslib.Electrical

variable {K : Type*} [Field K]

section NPort

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The port voltages `V` and currents `I` (each current into its port) **satisfy the scattering
matrix** `S` for the reference impedance `z0`: the reflected waves `V - z0 I` are `S` times the
incident waves `V + z0 I`. -/
@[expose] def SatisfiesScattering (z0 : K) (S : Matrix n n K) (V I : n → K) : Prop :=
  V - z0 • I = S *ᵥ (V + z0 • I)

omit [DecidableEq n] in
/-- **Every incident wave is realized**: for `a` and the reflected wave `S a`, the port behaviour
`V = (a + S a) / 2`, `I = (a - S a) / (2 z0)` has incident wave `V + z0 I = a` and reflected wave
`V - z0 I = S a`, so it satisfies `S`. -/
theorem exists_add_smul_eq_sub_smul_eq [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    (S : Matrix n n K) (a : n → K) : ∃ V I : n → K, V + z0 • I = a ∧ V - z0 • I = S *ᵥ a := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨(2⁻¹ : K) • (a + S *ᵥ a), (2 * z0)⁻¹ • (a - S *ᵥ a), ?_, ?_⟩ <;>
    ext j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    grind

omit [DecidableEq n] in
/-- A port behaviour has at most one scattering matrix: every incident wave `a` is that of some
`(V, I)` satisfying `S` (`exists_add_smul_eq_sub_smul_eq`). -/
theorem scattering_ext [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0) {S S' : Matrix n n K}
    (h : ∀ V I, SatisfiesScattering z0 S V I ↔ SatisfiesScattering z0 S' V I) : S = S' := by
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun a => ?_)
  obtain ⟨V, I, ha, hb⟩ := exists_add_smul_eq_sub_smul_eq hz0 S a
  simpa only [SatisfiesScattering, Matrix.mulVecLin_apply, ha, hb] using
    (h V I).1 (by rw [SatisfiesScattering, ha, hb])

/-- The **scattering matrix of an impedance matrix** `Z`: `(Z - z0 1) (Z + z0 1)⁻¹`. -/
@[expose] noncomputable def scatteringOfImpedance (z0 : K) (Z : Matrix n n K) : Matrix n n K :=
  (Z - z0 • 1) * (Z + z0 • 1)⁻¹

/-- The **scattering matrix of an admittance matrix** `Y`: `(1 - z0 Y) (1 + z0 Y)⁻¹`. -/
@[expose] noncomputable def scatteringOfAdmittance (z0 : K) (Y : Matrix n n K) : Matrix n n K :=
  (1 - z0 • Y) * (1 + z0 • Y)⁻¹

/-- The **impedance matrix of a scattering matrix** `S`: `z0 (1 + S) (1 - S)⁻¹`. -/
@[expose] noncomputable def impedanceOfScattering (z0 : K) (S : Matrix n n K) : Matrix n n K :=
  z0 • (1 + S) * (1 - S)⁻¹

private theorem eq_mul_nonsing_inv_mulVec_iff {A B : Matrix n n K} (hB : B.det ≠ 0)
    (hcomm : B * A = A * B) (x y : n → K) : x = (A * B⁻¹) *ᵥ y ↔ B *ᵥ x = A *ᵥ y := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hinj : Function.Injective (B *ᵥ ·) :=
    Function.LeftInverse.injective (g := (B⁻¹ *ᵥ ·)) fun v => by
      dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [← hinj.eq_iff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- `scatteringOfImpedance z0 Z` describes the port behaviour `V = Z I`, when
`det (Z + z0 1) ≠ 0`. -/
theorem satisfiesScattering_scatteringOfImpedance_iff [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Z : Matrix n n K} (hZ : (Z + z0 • 1).det ≠ 0) (V I : n → K) :
    SatisfiesScattering z0 (scatteringOfImpedance z0 Z) V I ↔ V = Z *ᵥ I := by
  rw [SatisfiesScattering, scatteringOfImpedance, eq_mul_nonsing_inv_mulVec_iff hZ (by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel),
    ← sub_eq_zero (b := (Z - z0 • 1) *ᵥ _), ← sub_eq_zero (a := V),
    ← smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hz0) (m := V - Z *ᵥ I)]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

/-- `scatteringOfAdmittance z0 Y` describes the port behaviour `I = Y V`, when
`det (1 + z0 Y) ≠ 0`. -/
theorem satisfiesScattering_scatteringOfAdmittance_iff [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Y : Matrix n n K} (hY : (1 + z0 • Y).det ≠ 0) (V I : n → K) :
    SatisfiesScattering z0 (scatteringOfAdmittance z0 Y) V I ↔ I = Y *ᵥ V := by
  rw [SatisfiesScattering, scatteringOfAdmittance, eq_mul_nonsing_inv_mulVec_iff hY (by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel),
    ← sub_eq_zero (b := (1 - z0 • Y) *ᵥ _), eq_comm (a := I), ← sub_eq_zero (a := Y *ᵥ V),
    ← smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hz0) (m := Y *ᵥ V - I)]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

/-- `impedanceOfScattering z0 S` describes the same port behaviour as `S`, when
`det (1 - S) ≠ 0`. -/
theorem eq_impedanceOfScattering_mulVec_iff {z0 : K} {S : Matrix n n K}
    (hS : (1 - S).det ≠ 0) (V I : n → K) :
    V = impedanceOfScattering z0 S *ᵥ I ↔ SatisfiesScattering z0 S V I := by
  rw [impedanceOfScattering, eq_mul_nonsing_inv_mulVec_iff hS (by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]),
    SatisfiesScattering, ← sub_eq_zero (a := (1 - S) *ᵥ V), ← sub_eq_zero (a := V - z0 • I)]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

/-- Converting an impedance matrix to a scattering matrix and back returns it. -/
theorem impedanceOfScattering_scatteringOfImpedance [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Z : Matrix n n K} (hZ : (Z + z0 • 1).det ≠ 0) :
    impedanceOfScattering z0 (scatteringOfImpedance z0 Z) = Z := by
  have hdet : (1 - scatteringOfImpedance z0 Z).det ≠ 0 := by
    refine Matrix.det_ne_zero_of_right_inverse (B := ((2 : K) * z0)⁻¹ • (Z + z0 • 1)) ?_
    rw [scatteringOfImpedance, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hZ), Matrix.mul_one,
      show Z + z0 • 1 - (Z - z0 • 1) = ((2 : K) * z0) • (1 : Matrix n n K) by module,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hz0), one_smul]
  refine Matrix.mulVecLin_injective (LinearMap.ext fun I => ?_)
  exact (satisfiesScattering_scatteringOfImpedance_iff hz0 hZ _ I).1
    ((eq_impedanceOfScattering_mulVec_iff hdet _ I).1 rfl)

/-- Converting a scattering matrix to an impedance matrix and back returns it. -/
theorem scatteringOfImpedance_impedanceOfScattering [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {S : Matrix n n K} (hS : (1 - S).det ≠ 0) :
    scatteringOfImpedance z0 (impedanceOfScattering z0 S) = S := by
  have hdet : (impedanceOfScattering z0 S + z0 • 1).det ≠ 0 := by
    refine Matrix.det_ne_zero_of_right_inverse (B := ((2 : K) * z0)⁻¹ • (1 - S)) ?_
    rw [impedanceOfScattering, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS), Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, show z0 • (1 + S) + z0 • (1 - S) = ((2 : K) * z0) • (1 : Matrix n n K) by
        module, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hz0), one_smul]
  refine scattering_ext hz0 fun V I => ?_
  rw [satisfiesScattering_scatteringOfImpedance_iff hz0 hdet,
    eq_impedanceOfScattering_mulVec_iff hS]

end NPort

namespace TwoPort

variable {z0 : K} {S A B C M N : Matrix (Fin 2) (Fin 2) K}

/-- The **transmission (`ABCD`) matrix of a scattering matrix**, defined when `S₂₁ ≠ 0`:
`A = ((1 + S₁₁)(1 - S₂₂) + S₁₂ S₂₁) / (2 S₂₁)`,
`B = z0 ((1 + S₁₁)(1 + S₂₂) - S₁₂ S₂₁) / (2 S₂₁)`,
`C = ((1 - S₁₁)(1 - S₂₂) - S₁₂ S₂₁) / (2 S₂₁ z0)`,
`D = ((1 - S₁₁)(1 + S₂₂) + S₁₂ S₂₁) / (2 S₂₁)`. -/
@[expose] def toABCD (z0 : K) (S : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (2 * S 1 0)⁻¹ • !![(1 + S 0 0) * (1 - S 1 1) + S 0 1 * S 1 0,
      z0 * ((1 + S 0 0) * (1 + S 1 1) - S 0 1 * S 1 0);
    ((1 - S 0 0) * (1 - S 1 1) - S 0 1 * S 1 0) / z0,
      (1 - S 0 0) * (1 + S 1 1) + S 0 1 * S 1 0]

/-- The **scattering matrix of a transmission matrix** `M = [[A, B], [C, D]]`, defined when
`d = A + B / z0 + C z0 + D ≠ 0`: `S₁₁ = (A + B / z0 - C z0 - D) / d`, `S₁₂ = 2 (A D - B C) / d`,
`S₂₁ = 2 / d`, `S₂₂ = (-A + B / z0 - C z0 + D) / d`. -/
@[expose] def ofABCD (z0 : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1)⁻¹ •
    !![M 0 0 + M 0 1 / z0 - M 1 0 * z0 - M 1 1, 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0);
      2, -M 0 0 + M 0 1 / z0 - M 1 0 * z0 + M 1 1]

/-- The **transfer (`T`) matrix of a scattering matrix**, defined when `S₂₁ ≠ 0`:
`T = (1 / S₂₁) [[1, -S₂₂], [S₁₁, -(S₁₁ S₂₂ - S₁₂ S₂₁)]]`, obtained by solving `b = S a` for the
waves at port 1 in terms of those at port 2, `(a₁, b₁) = T (b₂, a₂)`, the convention of
[Pozar 2012, Problem 4.29, pp. 225–226][Pozar2012]. Its property proved here is that cascading
multiplies transfer matrices (`toTransfer_star`). -/
@[expose] def toTransfer (S : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (S 1 0)⁻¹ • !![1, -S 1 1; S 0 0, -(S 0 0 * S 1 1 - S 0 1 * S 1 0)]

/-- The **scattering matrix of a transfer matrix**, defined when `T₁₁ ≠ 0`:
`S = (1 / T₁₁) [[T₂₁, T₁₁ T₂₂ - T₁₂ T₂₁], [1, -T₁₂]]`. -/
@[expose] def ofTransfer (T : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (T 0 0)⁻¹ • !![T 1 0, T 0 0 * T 1 1 - T 0 1 * T 1 0; 1, -T 0 1]

/-- The **Redheffer star product** of two scattering matrices, the scattering matrix of their
cascade, defined when the loop factor `1 - A₂₂ B₁₁` is nonzero:
`S₁₁ = A₁₁ + A₁₂ B₁₁ A₂₁ / (1 - A₂₂ B₁₁)`, `S₁₂ = A₁₂ B₁₂ / (1 - A₂₂ B₁₁)`,
`S₂₁ = B₂₁ A₂₁ / (1 - A₂₂ B₁₁)`, `S₂₂ = B₂₂ + B₂₁ A₂₂ B₁₂ / (1 - A₂₂ B₁₁)`. -/
@[expose] def star (A B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![A 0 0 + A 0 1 * B 0 0 * A 1 0 / (1 - A 1 1 * B 0 0), A 0 1 * B 0 1 / (1 - A 1 1 * B 0 0);
    B 1 0 * A 1 0 / (1 - A 1 1 * B 0 0), B 1 1 + B 1 0 * A 1 1 * B 0 1 / (1 - A 1 1 * B 0 0)]

/-- The input reflection coefficient of a two-port **terminated** at port 2 by a load with
reflection coefficient `Γ`: `S₁₁ + S₁₂ S₂₁ Γ / (1 - S₂₂ Γ)`, the Möbius map
`Γ ↦ (S₁₁ + (S₁₂ S₂₁ - S₁₁ S₂₂) Γ) / (1 - S₂₂ Γ)`. -/
@[expose] def terminate (S : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  S 0 0 + S 0 1 * S 1 0 * Γ / (1 - S 1 1 * Γ)

/-- **De-embedding**: the load reflection coefficient that `terminate S` maps to `Γ`, the inverse
Möbius map `Γ ↦ (Γ - S₁₁) / (S₁₂ S₂₁ + S₂₂ (Γ - S₁₁))`. -/
@[expose] def deembed (S : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  (Γ - S 0 0) / (S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0))

private theorem satisfiesScattering_iff {V I : Fin 2 → K} :
    SatisfiesScattering z0 S V I ↔
      V 0 - z0 * I 0 = S 0 0 * (V 0 + z0 * I 0) + S 0 1 * (V 1 + z0 * I 1) ∧
      V 1 - z0 * I 1 = S 1 0 * (V 0 + z0 * I 0) + S 1 1 * (V 1 + z0 * I 1) := by
  simp [SatisfiesScattering, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Converting a scattering matrix with `S₂₁ ≠ 0` to its transmission matrix and back returns
it. -/
theorem ofABCD_toABCD [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0) :
    ofABCD z0 (toABCD z0 S) = S := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofABCD, toABCD] <;> grind

/-- Converting a transmission matrix with `A + B / z0 + C z0 + D ≠ 0` to its scattering matrix
and back returns it. -/
theorem toABCD_ofABCD [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) : toABCD z0 (ofABCD z0 M) = M := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  rw [toABCD, ofABCD]
  generalize hΔ : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 = Δ at hM ⊢
  fin_cases i <;> fin_cases j <;>
    simp <;> grind

/-- **`S → ABCD`**: when `S₂₁ ≠ 0`, `toABCD z0 S` describes the same port behaviour as `S`. -/
theorem satisfiesABCD_toABCD_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0)
    (V I : Fin 2 → K) : SatisfiesABCD (toABCD z0 S) V I ↔ SatisfiesScattering z0 S V I := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [satisfiesABCD_iff, satisfiesScattering_iff, toABCD, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  grind

/-- **`ABCD → S`**: when `A + B / z0 + C z0 + D ≠ 0`, `ofABCD z0 M` describes the same port
behaviour as `M`. -/
theorem satisfiesScattering_ofABCD_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesScattering z0 (ofABCD z0 M) V I ↔ SatisfiesABCD M V I := by
  have hS : ofABCD z0 M 1 0 ≠ 0 := by
    simp only [ofABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hM) two_ne_zero
  rw [← satisfiesABCD_toABCD_iff hz0 hS, toABCD_ofABCD hz0 hM]

private theorem exists_waves [NeZero (2 : K)] (hz0 : z0 ≠ 0) (x y : K) :
    ∃ v i : K, v + z0 * i = x ∧ v - z0 * i = y := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact ⟨(x + y) / 2, (x - y) / (2 * z0), by grind, by grind⟩

/-- **The scattering matrix of a cascade is the Redheffer star product**, when the loop factor
`1 - A₂₂ B₁₁` is nonzero. -/
theorem satisfiesScattering_star_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesScattering z0 (star A B) V I ↔
      cascade (SatisfiesScattering z0 A) (SatisfiesScattering z0 B) V I := by
  simp only [cascade, satisfiesScattering_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    star, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one]
  generalize V 0 + z0 * I 0 = a0, V 0 - z0 * I 0 = b0, V 1 + z0 * I 1 = a1, V 1 - z0 * I 1 = b1
  constructor
  · rintro ⟨h1, h2'⟩
    set y := (A 1 0 * a0 + A 1 1 * B 0 1 * a1) / (1 - A 1 1 * B 0 0)
    set x := B 0 0 * y + B 0 1 * a1
    obtain ⟨v, i, hx, hy⟩ := exists_waves hz0 x y
    refine ⟨v, i, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, hx, hy] <;>
      grind
  · rintro ⟨v, i, ⟨hA1, hA2⟩, hB1, hB2⟩
    simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hB1 hB2
    generalize v + z0 * i = x, v - z0 * i = y at hA1 hA2 hB1 hB2
    grind

private theorem star_one_zero_ne_zero (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B 1 0 ≠ 0 := by
  simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
  exact div_ne_zero (mul_ne_zero hB hA) hd

/-- **Cascade in `ABCD` form**: the transmission matrix of `star A B` is the product of those of `A`
and `B`. -/
theorem toABCD_star [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : toABCD z0 (star A B) = toABCD z0 A * toABCD z0 B := by
  refine abcd_ext fun V I => ?_
  rw [satisfiesABCD_toABCD_iff hz0 (star_one_zero_ne_zero hA hB hd),
    satisfiesScattering_star_iff hz0 hd, satisfiesABCD_mul_iff]
  simp only [cascade, satisfiesABCD_toABCD_iff hz0 hA, satisfiesABCD_toABCD_iff hz0 hB]

/-- The star product is the `ABCD` product converted back. -/
theorem star_eq_ofABCD_mul [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B = ofABCD z0 (toABCD z0 A * toABCD z0 B) := by
  rw [← toABCD_star hz0 hA hB hd, ofABCD_toABCD hz0 (star_one_zero_ne_zero hA hB hd)]

/-- Converting a scattering matrix with `S₂₁ ≠ 0` to its transfer matrix and back returns it. -/
theorem ofTransfer_toTransfer (hS : S 1 0 ≠ 0) : ofTransfer (toTransfer S) = S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofTransfer, toTransfer] <;> grind

/-- **Cascade in `T` form**: the transfer matrix of `star A B` is the product of those of `A` and
`B`. -/
theorem toTransfer_star (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0) (hd : 1 - A 1 1 * B 0 0 ≠ 0) :
    toTransfer (star A B) = toTransfer A * toTransfer B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toTransfer, star, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The star product is the `T` product converted back. -/
theorem star_eq_ofTransfer_mul (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B = ofTransfer (toTransfer A * toTransfer B) := by
  rw [← toTransfer_star hA hB hd, ofTransfer_toTransfer (star_one_zero_ne_zero hA hB hd)]

/-- **Associativity of the star product** where the three loop factors are nonzero. (The fourth,
`1 - A₂₂ (star B C)₁₁`, is then nonzero too.) -/
theorem star_assoc (hAB : 1 - A 1 1 * B 0 0 ≠ 0) (hBC : 1 - B 1 1 * C 0 0 ≠ 0)
    (hABC : 1 - star A B 1 1 * C 0 0 ≠ 0) : star (star A B) C = star A (star B C) := by
  let D := 1 - A 1 1 * B 0 0 - B 1 1 * C 0 0 +
    A 1 1 * C 0 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)
  have e1 : 1 - (B 1 1 + B 1 0 * A 1 1 * B 0 1 / (1 - A 1 1 * B 0 0)) * C 0 0 =
      D / (1 - A 1 1 * B 0 0) := by grind
  have e2 : 1 - A 1 1 * (B 0 0 + B 0 1 * C 0 0 * B 1 0 / (1 - B 1 1 * C 0 0)) =
      D / (1 - B 1 1 * C 0 0) := by grind
  have hD : D ≠ 0 := by
    simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.isValue, e1] at hABC
    exact (div_ne_zero_iff.1 hABC).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, e1, e2]
  all_goals
    generalize h3 : D = d3 at hD ⊢
    generalize h1 : 1 - A 1 1 * B 0 0 = d1 at hAB ⊢
    generalize h2 : 1 - B 1 1 * C 0 0 = d2 at hBC ⊢
    field_simp
  all_goals
    subst h1 h2 h3
    ring

/-- **Termination**: loading port 2 by `Γ` (`a₂ = Γ b₂`) leaves the one-port with reflection
coefficient `terminate S Γ` at port 1, when `1 - S₂₂ Γ ≠ 0`. -/
theorem satisfiesScattering_terminate_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    {Γ : K} (hΓ : 1 - S 1 1 * Γ ≠ 0) (V I : K) :
    (∃ v i : K, SatisfiesScattering z0 S ![V, v] ![I, i] ∧ v + z0 * i = Γ * (v - z0 * i)) ↔
      V - z0 * I = terminate S Γ * (V + z0 * I) := by
  simp only [satisfiesScattering_iff, Matrix.cons_val_zero, Matrix.cons_val_one, terminate]
  generalize V + z0 * I = a0, V - z0 * I = b0
  constructor
  · rintro ⟨v, i, ⟨h1, h2'⟩, hL⟩
    generalize v + z0 * i = x, v - z0 * i = y at h1 h2' hL
    grind
  · intro h
    set y := S 1 0 * a0 / (1 - S 1 1 * Γ)
    obtain ⟨v, i, hx, hy⟩ := exists_waves hz0 (Γ * y) y
    exact ⟨v, i, ⟨by grind, by grind⟩, by grind⟩

/-- De-embedding inverts termination: `deembed S (terminate S Γ) = Γ` when `S₁₂ S₂₁ ≠ 0` and
`1 - S₂₂ Γ ≠ 0`. -/
theorem deembed_terminate (hS : S 0 1 * S 1 0 ≠ 0) {Γ : K} (hΓ : 1 - S 1 1 * Γ ≠ 0) :
    deembed S (terminate S Γ) = Γ := by
  simp only [deembed, terminate]
  grind

/-- The termination denominator at a de-embedded load:
`1 - S₂₂ deembed S Γ = S₁₂ S₂₁ / (S₁₂ S₂₁ + S₂₂ (Γ - S₁₁))`, when the denominator of
`deembed S Γ` is nonzero. -/
theorem one_sub_mul_deembed {Γ : K} (hΓ : S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0) ≠ 0) :
    1 - S 1 1 * deembed S Γ = S 0 1 * S 1 0 / (S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0)) := by
  simp only [deembed]
  grind

/-- Termination inverts de-embedding: `terminate S (deembed S Γ) = Γ` when `S₁₂ S₂₁ ≠ 0` and the
denominator `S₁₂ S₂₁ + S₂₂ (Γ - S₁₁)` of `deembed S Γ` is nonzero. -/
theorem terminate_deembed (hS : S 0 1 * S 1 0 ≠ 0) {Γ : K}
    (hΓ : S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0) ≠ 0) : terminate S (deembed S Γ) = Γ := by
  simp only [terminate, deembed]
  grind

end TwoPort

end Cslib.Electrical
