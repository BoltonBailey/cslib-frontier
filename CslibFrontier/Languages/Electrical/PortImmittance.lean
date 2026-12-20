/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
import CslibFrontier.Tactic.LinarithCast

/-!
# Impedance and admittance of one-ports on frequency bands

A one-port's driving-point impedance `Z (s)` and admittance `Y (s) = 1 / Z (s)` are rational
functions of `s`. Here they are given exactly, as a `Cslib.Electrical.Immittance`: two rational
coefficient lists `num` and `den` with value `num (s) / den (s)` (`Immittance.eval`), defined where
`den (s) ≠ 0`. Series connection adds impedances and parallel connection adds admittances
(`Immittance.eval_add`, with the instance `+`), and `F⁻¹` switches between the two
(`Immittance.eval_inv`).

## From netlist text

The port of a netlist text is a voltage source `V` driving the port node, read with the probe
`.probe i V`, as in the power-delivery pilot `CslibFrontierTests.AM62PxPDN`. A checked realization
`G : Cslib.LinearAlgebra.RatLTI n 1 1` then has the source voltage as its input and the current of
`V` in the direction of its element law (from the port node through `V`, minus the current the
one-port draws) as its output, so the **driving-point admittance** is `Y (s) = -H (s)`
(`Cslib.Electrical.drivingPointAdmittance`) and the **driving-point impedance** is
`Z (s) = -1 / H (s)` (`Cslib.Electrical.drivingPointImpedance`). A voltage-source port suits
one-ports whose impedance is improper (inductive at high frequency), which have no proper
realization with a current-source port. `Cslib.Electrical.portAdmittance G` is `Y` as an
immittance, from the Faddeev–LeVerrier numerator and characteristic polynomial of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`; where `det (s I - A) ≠ 0` it is the
driving-point admittance, and its inverse the driving-point impedance
(`Cslib.Electrical.drivingPointAdmittance_eq`, `Cslib.Electrical.drivingPointImpedance_eq`).
`Cslib.Electrical.poleFreeOn` checks that `det (i ω I - A) ≠ 0` on a band.

## Bounds on a band

At `s = i ω`, writing `num (i ω) = a + i ω b` and `den (i ω) = c + i ω d` with `a, b, c, d` real
polynomials in `u = ω²` (`Cslib.LinearAlgebra.evenOdd`),

  `Re F = (a c + u b d) / Q`, `Im F = ω (b c - a d) / Q`, `|F|² = (a² + u b²) / Q`,

with `Q = c² + u d² = |den (i ω)|²` (`Immittance.reNum`, `Immittance.imNum`,
`Immittance.absNum`, `Immittance.absDen`). An `ImmittanceBounds` lists optional lower and upper
bounds on the real part (resistance `R` of `Z`, conductance `G` of `Y`), the imaginary part
(reactance `X`, susceptance `B`) and the modulus; a bound `0` states a sign, so `imLo = some 0` on
an impedance says "inductive on this band". `Immittance.checkOn F B E` clears the denominator `Q`
and checks each bound as the nonnegativity of a real polynomial on the band, by the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign` (as the gain checks of
`FrequencyCertificate` do): in `u` on `[lo², hi²]` for the real part and the modulus, and in `ω` on
`[lo, hi]` for the imaginary part, which is odd in `ω`. It also checks that `Q` has no root on the
band. An accepted check proves `Immittance.Encloses F E (ω * I)`: `den (i ω) ≠ 0` and `F (i ω)`
satisfies the bounds, at every `ω ≥ 0` of the band (`Immittance.encloses_of_checkOn`). By
conjugate symmetry the real part and the modulus are the same at `-ω` and the imaginary part
changes sign. An identically vanishing polynomial is accepted, so exact bounds such as `Re Z = R`
of a resistor pass.

A nonnegative resistance on a band is a local check; passivity at all frequencies is the
positive-real certificate of #8858 milestone 3.

## Violation witnesses

`Immittance.verdict F B E` returns a `Cslib.LinearAlgebra.GainVerdict`: `proved` when the check
accepts, otherwise `violated ω` for a rational `ω ≥ 0` of the band where `den (i ω) ≠ 0` and the
exact rational values of the real part, the imaginary part and the squared modulus break a bound
(`ImmittanceBounds.violated`), otherwise `inconclusive`. Candidates are the untrusted sign
samples (`Cslib.LinearAlgebra.witnessCandidates`) of the checked polynomials; only the final
rational check is trusted (`Immittance.verdict_holds`).

## Composition

`ImmittanceBounds.add` composes bounds of two immittances into bounds of their sum, the series
connection of impedances or the parallel connection of admittances: rectangular bounds add, and the
modulus obeys the triangle inequality. `ImmittanceBounds.inv` composes bounds of `Z` into bounds of
`Y = 1 / Z`; it needs a lower bound `|Z| ≥ m > 0` (`ImmittanceBounds.awayFromZero`), and then
`|Y| ≤ 1 / m`, `Re Y = Re Z / |Z|²` and `Im Y = -Im Z / |Z|²` with `1 / |Z|²` in
`[1 / M², 1 / m²]` for an upper bound `M` (or in `[0, 1 / m²]`). Both sharpen their result with
`ImmittanceBounds.tighten`, which derives modulus bounds from the rectangle (`|z| ≥ |Re z|`,
`|z| ≤ |Re z| + |Im z|`) and the rectangle from the modulus. `Immittance.Encloses.add` and
`Immittance.Encloses.inv` carry enclosures through the immittance algebra, and
`Immittance.Encloses.of_sameAs` moves an enclosure to another immittance with the same value
(`Immittance.sameAs`, equality of the cross products `num₁ den₂ = num₂ den₁`). This is how the
bounds of a ladder's sections give bounds on the input impedance of the ladder's netlist.

The interval product of `ABCD` enclosures of two-ports is
`CslibFrontier.Languages.Electrical.TwoPortBounds`; Brune's condition for series and parallel
two-ports on bands is not treated here (#9014 milestone 2).

## Main definitions

* `Cslib.Electrical.Immittance`, `Immittance.eval`, the instances `+` and `⁻¹`,
  `Immittance.sameAs`.
* `Cslib.Electrical.drivingPointAdmittance`, `Cslib.Electrical.drivingPointImpedance`,
  `Cslib.Electrical.portAdmittance`, `Cslib.Electrical.poleFreeOn`.
* `Cslib.Electrical.ImmittanceBounds`, `ImmittanceBounds.Holds`, `Immittance.Encloses`,
  `Immittance.checkOn`, `ImmittanceBounds.violated`, `Immittance.verdict`.
* `ImmittanceBounds.tighten`, `ImmittanceBounds.add`, `ImmittanceBounds.inv`,
  `ImmittanceBounds.awayFromZero`.

## Main results

* `Immittance.encloses_of_checkOn`: soundness of the band check.
* `Immittance.verdict_holds`: each verdict is correct.
* `ImmittanceBounds.Holds.add`, `ImmittanceBounds.Holds.inv`, `ImmittanceBounds.Holds.tighten`,
  `Immittance.Encloses.add`, `Immittance.Encloses.inv`, `Immittance.Encloses.of_sameAs`:
  composition.
* `Cslib.Electrical.drivingPointAdmittance_eq`, `Cslib.Electrical.drivingPointImpedance_eq`,
  `Cslib.Electrical.charCoeffs_ne_zero_of_poleFreeOn`: the link to a checked realization.
* `Cslib.Electrical.drivingPointAdmittance_holds`, `Cslib.Electrical.drivingPointImpedance_holds`:
  checked bounds on the driving-point admittance and impedance of a realization on a band;
  `Cslib.Electrical.drivingPointImpedance_holds_of_sameAs`: composed bounds on it.
-/

public section

open Polynomial Complex Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

/-- A one-port **immittance** (an impedance or an admittance) as an exact rational function of `s`,
`num (s) / den (s)`, with rational coefficient lists, the constant coefficient first. -/
structure Immittance where
  /-- The numerator's coefficients. -/
  num : List ℚ
  /-- The denominator's coefficients. -/
  den : List ℚ

namespace Immittance

/-- The value `num (s) / den (s)`; it is the junk value `0` where `den (s) = 0`. -/
noncomputable def eval (F : Immittance) (s : ℂ) : ℂ :=
  aeval s (ofCoeffList F.num) / aeval s (ofCoeffList F.den)

/-- The value as the quotient of the numerator and denominator polynomials at `s`. -/
theorem eval_def (F : Immittance) (s : ℂ) :
    F.eval s = aeval s (ofCoeffList F.num) / aeval s (ofCoeffList F.den) := by
  rw [eval]

/-- The sum, for series impedances or parallel admittances:
`(num₁ den₂ + num₂ den₁) / (den₁ den₂)`. -/
instance : Add Immittance where
  add F G := ⟨CoeffList.add (CoeffList.mul F.num G.den) (CoeffList.mul G.num F.den),
    CoeffList.mul F.den G.den⟩

/-- The reciprocal `den / num`, from an impedance to the admittance or back. -/
instance : Inv Immittance where
  inv F := ⟨F.den, F.num⟩

private theorem add_def (F G : Immittance) :
    F + G = ⟨CoeffList.add (CoeffList.mul F.num G.den) (CoeffList.mul G.num F.den),
      CoeffList.mul F.den G.den⟩ := rfl

@[simp] theorem inv_num (F : Immittance) : F⁻¹.num = F.den := rfl

@[simp] theorem inv_den (F : Immittance) : F⁻¹.den = F.num := rfl

/-- The value of the reciprocal is the reciprocal of the value, at every `s`. -/
theorem eval_inv (F : Immittance) (s : ℂ) : F⁻¹.eval s = (F.eval s)⁻¹ := by
  simp only [eval, inv_num, inv_den, inv_div]

/-- The value of a sum is the sum of the values where both denominators are nonzero. -/
theorem eval_add {F G : Immittance} {s : ℂ} (hF : aeval s (ofCoeffList F.den) ≠ 0)
    (hG : aeval s (ofCoeffList G.den) ≠ 0) : (F + G).eval s = F.eval s + G.eval s := by
  simp only [eval, add_def, CoeffList.ofCoeffList_add, CoeffList.ofCoeffList_mul, map_add, map_mul]
  field_simp

/-- **Same value.** Whether the cross products `num₁ den₂` and `num₂ den₁` have the same
coefficients, so that `F` and `G` are the same rational function. -/
@[expose] def sameAs (F G : Immittance) : Bool :=
  decide (CoeffList.mul F.num G.den = CoeffList.mul G.num F.den)

private theorem sameAs_aeval {F G : Immittance} (h : F.sameAs G = true) (s : ℂ) :
    aeval s (ofCoeffList F.num) * aeval s (ofCoeffList G.den) =
      aeval s (ofCoeffList G.num) * aeval s (ofCoeffList F.den) := by
  simpa only [CoeffList.ofCoeffList_mul, map_mul] using
    congrArg (fun l => aeval s (ofCoeffList l)) (of_decide_eq_true h)

/-- Immittances with the same value (`sameAs`) agree wherever both denominators are nonzero. -/
theorem eval_eq_of_sameAs {F G : Immittance} (h : F.sameAs G = true) {s : ℂ}
    (hF : aeval s (ofCoeffList F.den) ≠ 0) (hG : aeval s (ofCoeffList G.den) ≠ 0) :
    F.eval s = G.eval s :=
  (div_eq_div_iff hF hG).2 (sameAs_aeval h s)

/-! ### Real part, imaginary part and modulus on the imaginary axis -/

/-- The numerator of the real part, in `u = ω²`: `Re F (i ω) = reNum (ω²) / absDen (ω²)`, the real
part of `num (i ω) * conj (den (i ω))` (`Cslib.LinearAlgebra.mulConjParts`). -/
@[expose] def reNum (F : Immittance) : List ℚ := (mulConjParts F.num F.den).1

/-- The numerator of the imaginary part over `ω`, in `u = ω²`:
`Im F (i ω) = ω imNum (ω²) / absDen (ω²)` (`Cslib.LinearAlgebra.mulConjParts`). -/
@[expose] def imNum (F : Immittance) : List ℚ := (mulConjParts F.num F.den).2

/-- The numerator of the squared modulus, in `u = ω²`: `|num (i ω)|²`. -/
@[expose] def absNum (F : Immittance) : List ℚ := sqAbsImag F.num

/-- The common denominator, in `u = ω²`: `|den (i ω)|²`. -/
@[expose] def absDen (F : Immittance) : List ℚ := sqAbsImag F.den

/-- **The parts at `i ω`.** For every real `ω`: `Re F (i ω) = reNum (ω²) / absDen (ω²)`,
`Im F (i ω) = ω imNum (ω²) / absDen (ω²)` and `|F (i ω)|² = absNum (ω²) / absDen (ω²)`, with
`absDen (ω²) = |den (i ω)|²`. -/
theorem parts_eval (F : Immittance) (ω : ℝ) :
    (F.eval (ω * I)).re = aeval (ω ^ 2) (ofCoeffList F.reNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      (F.eval (ω * I)).im = ω * aeval (ω ^ 2) (ofCoeffList F.imNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      ‖F.eval (ω * I)‖ ^ 2 = aeval (ω ^ 2) (ofCoeffList F.absNum) /
        aeval (ω ^ 2) (ofCoeffList F.absDen) ∧
      aeval (ω ^ 2) (ofCoeffList F.absDen) = normSq (aeval ((ω : ℂ) * I) (ofCoeffList F.den)) := by
  have hQ : aeval (ω ^ 2) (ofCoeffList F.absDen) =
      normSq (aeval ((ω : ℂ) * I) (ofCoeffList F.den)) := (normSq_aeval F.den ω).symm
  have hev : F.eval (ω * I) =
      (((aeval (ω ^ 2) (ofCoeffList F.reNum) : ℝ) : ℂ) +
        (ω : ℂ) * I * ((aeval (ω ^ 2) (ofCoeffList F.imNum) : ℝ) : ℂ)) /
        (aeval (ω ^ 2) (ofCoeffList F.absDen) : ℂ) := by
    rw [eval, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, aeval_mul_conj F.num F.den ω,
      ← hQ, ofReal_inv, ← div_eq_mul_inv, reNum, imNum]
  refine ⟨by simp [hev], by simp [hev], ?_, hQ⟩
  rw [eval, Complex.sq_norm, normSq_div, normSq_aeval, normSq_aeval]
  rfl

/-! ### Bounds and the band check -/

end Immittance

/-- **Bounds on an immittance value** `z`: optional lower and upper bounds on `Re z` (resistance
or conductance), `Im z` (reactance or susceptance) and `‖z‖`; `none` is no bound. -/
structure ImmittanceBounds where
  /-- A lower bound on the real part. -/
  reLo : Option ℚ := none
  /-- An upper bound on the real part. -/
  reHi : Option ℚ := none
  /-- A lower bound on the imaginary part. -/
  imLo : Option ℚ := none
  /-- An upper bound on the imaginary part. -/
  imHi : Option ℚ := none
  /-- A lower bound on the modulus. -/
  absLo : Option ℚ := none
  /-- An upper bound on the modulus. -/
  absHi : Option ℚ := none
  deriving DecidableEq, Repr

namespace ImmittanceBounds

/-- `z` satisfies every bound of `E`. -/
@[expose] def Holds (E : ImmittanceBounds) (z : ℂ) : Prop :=
  (∀ a ∈ E.reLo, (a : ℝ) ≤ z.re) ∧ (∀ b ∈ E.reHi, z.re ≤ b) ∧
    (∀ a ∈ E.imLo, (a : ℝ) ≤ z.im) ∧ (∀ b ∈ E.imHi, z.im ≤ b) ∧
    (∀ a ∈ E.absLo, (a : ℝ) ≤ ‖z‖) ∧ (∀ b ∈ E.absHi, ‖z‖ ≤ b)

/-- Whether the exact values `re`, `im` and `sq` of the real part, the imaginary part and the
squared modulus of a value break a bound of `E`. -/
@[expose] def violated (E : ImmittanceBounds) (re im sq : ℚ) : Bool :=
  E.reLo.any (fun a => decide (re < a)) || E.reHi.any (fun b => decide (b < re)) ||
    E.imLo.any (fun a => decide (im < a)) || E.imHi.any (fun b => decide (b < im)) ||
    E.absLo.any (fun a => decide (0 ≤ a ∧ sq < a * a)) ||
    E.absHi.any (fun b => decide (b < 0 ∨ b * b < sq))

/-- A value whose parts break a bound (`violated`) does not satisfy the bounds. -/
theorem not_holds_of_violated {E : ImmittanceBounds} {re im sq : ℚ}
    (h : E.violated re im sq = true) {z : ℂ} (hre : z.re = re) (him : z.im = im)
    (hsq : ‖z‖ ^ 2 = sq) : ¬ E.Holds z := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [violated, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) |
    ⟨a, ha, h | h⟩
  · cast_linarith only [h1 a ha, hre, h]
  · cast_linarith only [h2 a ha, hre, h]
  · cast_linarith only [h3 a ha, him, h]
  · cast_linarith only [h4 a ha, him, h]
  · cast_nlinarith only [h5 a ha, hsq, h.1, h.2]
  · cast_linarith only [h6 a ha, h, norm_nonneg z]
  · cast_nlinarith only [h6 a ha, hsq, h, norm_nonneg z]

end ImmittanceBounds

namespace Immittance

/-- **`F` encloses its value in `E` at `s`**: `den (s) ≠ 0`, so `F (s)` is a value of the rational
function, and it satisfies the bounds. -/
@[expose] def Encloses (F : Immittance) (E : ImmittanceBounds) (s : ℂ) : Prop :=
  aeval s (ofCoeffList F.den) ≠ 0 ∧ E.Holds (F.eval s)

/-- A polynomial that is empty (identically zero: the coefficient-list operations trim to `[]`) or
passes `nonnegOn` is nonnegative on the band. -/
private theorem nonneg_of_nonnegOrZero {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : (cs.isEmpty || nonnegOn cs a hi) = true) {x : ℝ} (hx : x ∈ bandSet a hi) :
    0 ≤ aeval x (ofCoeffList cs) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp [List.isEmpty_iff.1 h]
  · simpa only [eval_map_algebraMap] using eval_nonneg_of_nonnegOn h hx

private theorem le_of_nonnegOrZero_sub {p q : List ℚ} {a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub p q).isEmpty || nonnegOn (CoeffList.sub p q) a hi) = true)
    (hx : x ∈ bandSet a hi) :
    aeval x (ofCoeffList q) ≤ aeval x (ofCoeffList p) := by
  simpa only [CoeffList.ofCoeffList_sub, map_sub, sub_nonneg] using nonneg_of_nonnegOrZero h hx

private theorem le_div_of_nonnegOrZero {num den : List ℚ} {c a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub num (CoeffList.smul c den)).isEmpty ||
      nonnegOn (CoeffList.sub num (CoeffList.smul c den)) a hi) = true)
    (hx : x ∈ bandSet a hi) (hQ : 0 < aeval x (ofCoeffList den)) :
    (c : ℝ) ≤ aeval x (ofCoeffList num) / aeval x (ofCoeffList den) :=
  (le_div_iff₀ hQ).2 <| by
    simpa only [CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast] using
      le_of_nonnegOrZero_sub h hx

private theorem div_le_of_nonnegOrZero {num den : List ℚ} {c a : ℚ} {hi : Option ℚ} {x : ℝ}
    (h : ((CoeffList.sub (CoeffList.smul c den) num).isEmpty ||
      nonnegOn (CoeffList.sub (CoeffList.smul c den) num) a hi) = true)
    (hx : x ∈ bandSet a hi) (hQ : 0 < aeval x (ofCoeffList den)) :
    aeval x (ofCoeffList num) / aeval x (ofCoeffList den) ≤ (c : ℝ) :=
  (div_le_iff₀ hQ).2 <| by
    simpa only [CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast] using
      le_of_nonnegOrZero_sub h hx

/-- **The band check.** On the band `B` (with `0 ≤ B.lo`): `absDen` has no root, and each bound
of `E`, with the denominator cleared, is a polynomial nonnegative on the band or identically zero
(`nonnegOrZero`), in `u = ω²` for the real part and the modulus and in `ω` for the imaginary
part. -/
@[expose] def checkOn (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) : Bool :=
  let nonnegOrZero (cs : List ℚ) (a : ℚ) (hi : Option ℚ) : Bool := cs.isEmpty || nonnegOn cs a hi
  decide (0 ≤ B.lo) && rootFreeOn F.absDen (B.lo * B.lo) B.sqHi &&
    E.reLo.all (fun c => nonnegOrZero (CoeffList.sub F.reNum (CoeffList.smul c F.absDen))
      (B.lo * B.lo) B.sqHi) &&
    E.reHi.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.smul c F.absDen) F.reNum)
      (B.lo * B.lo) B.sqHi) &&
    E.imLo.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.shift 1 (spreadSq F.imNum))
      (CoeffList.smul c (spreadSq F.absDen))) B.lo B.hi) &&
    E.imHi.all (fun c => nonnegOrZero (CoeffList.sub (CoeffList.smul c (spreadSq F.absDen))
      (CoeffList.shift 1 (spreadSq F.imNum))) B.lo B.hi) &&
    E.absLo.all (fun c => decide (0 ≤ c) && nonnegOrZero
      (CoeffList.sub F.absNum (CoeffList.smul (c * c) F.absDen)) (B.lo * B.lo) B.sqHi) &&
    E.absHi.all (fun c => decide (0 ≤ c) && nonnegOrZero
      (CoeffList.sub (CoeffList.smul (c * c) F.absDen) F.absNum) (B.lo * B.lo) B.sqHi)

/-- **Soundness of the band check**: at every `ω ≥ 0` of the band, `den (i ω) ≠ 0` and `F (i ω)`
satisfies the bounds. -/
theorem encloses_of_checkOn {F : Immittance} {B : FreqBand} {E : ImmittanceBounds}
    (h : F.checkOn B E = true) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    F.Encloses E (ω * I) := by
  simp only [checkOn, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hQ⟩, hrl⟩, hrh⟩, hil⟩, hih⟩, hal⟩, hah⟩ := h
  have hu := FreqBand.sq_mem_bandSet hlo hω
  have hw := FreqBand.mem_bandSet h0 hω
  obtain ⟨hre, him, habs, hQd⟩ := F.parts_eval ω
  have hQne : aeval (ω ^ 2) (ofCoeffList F.absDen) ≠ 0 := by
    simpa only [eval_map_algebraMap] using eval_ne_zero_of_rootFreeOn hQ hu
  have hQpos : 0 < aeval (ω ^ 2) (ofCoeffList F.absDen) :=
    lt_of_le_of_ne (hQd ▸ normSq_nonneg _) hQne.symm
  have hQω : 0 < aeval ω (ofCoeffList (spreadSq F.absDen)) := by
    simpa only [aeval_spreadSq] using hQpos
  have him' : (F.eval (ω * I)).im =
      aeval ω (ofCoeffList (CoeffList.shift 1 (spreadSq F.imNum))) /
        aeval ω (ofCoeffList (spreadSq F.absDen)) := by
    simpa only [CoeffList.ofCoeffList_shift, map_mul, aeval_X, pow_one, aeval_spreadSq] using him
  exact ⟨fun h0' => hQne (by rw [hQd, h0', map_zero]),
    fun c hc => hre ▸ le_div_of_nonnegOrZero (hrl c hc) hu hQpos,
    fun c hc => hre ▸ div_le_of_nonnegOrZero (hrh c hc) hu hQpos,
    fun c hc => him' ▸ le_div_of_nonnegOrZero (hil c hc) hw hQω,
    fun c hc => him' ▸ div_le_of_nonnegOrZero (hih c hc) hw hQω,
    fun c hc => (sq_le_sq₀ (by exact_mod_cast (hal c hc).1) (norm_nonneg _)).1
      (by simpa only [habs, Rat.cast_mul, sq] using le_div_of_nonnegOrZero (hal c hc).2 hu hQpos),
    fun c hc => (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast (hah c hc).1)).1
      (by simpa only [habs, Rat.cast_mul, sq] using div_le_of_nonnegOrZero (hah c hc).2 hu hQpos)⟩

/-! ### Violation witnesses -/

/-- **Witness-point check**: `0 ≤ ω`, `ω` in the band, and `absDen (ω²) ≠ 0`, so that
`den (i ω) ≠ 0`. -/
@[expose] def pointOk (F : Immittance) (B : FreqBand) (ω : ℚ) : Bool :=
  decide (0 ≤ ω) && B.memRat ω && evalAt F.absDen (ω * ω) != 0

/-- The first sign sample (`witnessCandidates`) of the checked polynomials (`polys`, in `ω`)
that passes `pointOk` and at which the exact rational real part, imaginary part and squared
modulus of `F (i ω)` break a bound of `E`. -/
@[expose] def findWitness (F : Immittance) (B : FreqBand) (E : ImmittanceBounds)
    (polys : List (List ℚ)) : Option ℚ :=
  (polys.flatMap fun P => witnessCandidates P B).find? fun ω =>
    F.pointOk B ω && E.violated (evalAt F.reNum (ω * ω) / evalAt F.absDen (ω * ω))
      (ω * evalAt F.imNum (ω * ω) / evalAt F.absDen (ω * ω))
      (evalAt F.absNum (ω * ω) / evalAt F.absDen (ω * ω))

/-- The checked polynomials of `checkOn`, as polynomials in `ω`, where the search for a witness
looks for negative values. -/
@[expose] def checkedPolys (F : Immittance) (E : ImmittanceBounds) : List (List ℚ) :=
  let ωd := spreadSq F.absDen
  let ωi := CoeffList.shift 1 (spreadSq F.imNum)
  E.reLo.toList.map (fun c => spreadSq (CoeffList.sub F.reNum (CoeffList.smul c F.absDen))) ++
    E.reHi.toList.map (fun c => spreadSq (CoeffList.sub (CoeffList.smul c F.absDen) F.reNum)) ++
    E.imLo.toList.map (fun c => CoeffList.sub ωi (CoeffList.smul c ωd)) ++
    E.imHi.toList.map (fun c => CoeffList.sub (CoeffList.smul c ωd) ωi) ++
    E.absLo.toList.map (fun c =>
      spreadSq (CoeffList.sub F.absNum (CoeffList.smul (c * c) F.absDen))) ++
    E.absHi.toList.map (fun c =>
      spreadSq (CoeffList.sub (CoeffList.smul (c * c) F.absDen) F.absNum))

/-- **The verdict** of the bounds `E` for `F` on the band `B`: `proved` if `checkOn` accepts,
otherwise `violated ω` for a witness found by `findWitness`, otherwise `inconclusive`. -/
@[expose] def verdict (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) : GainVerdict :=
  .ofCheck (F.checkOn B E) fun _ => F.findWitness B E (F.checkedPolys E)

/-- **The verdict is correct.** `proved`: `F (i ω)` satisfies the bounds at every `ω ≥ 0` of the
band. `violated ω`: `ω` is in the band, `den (i ω) ≠ 0`, and `ω ≥ 0` with `F (i ω)` breaking a
bound. -/
theorem verdict_holds (F : Immittance) (B : FreqBand) (E : ImmittanceBounds) :
    (F.verdict B E).HoldsWhere B (fun ω => aeval ((ω : ℂ) * I) (ofCoeffList F.den) ≠ 0)
      (fun ω => 0 ≤ ω → E.Holds (F.eval (ω * I))) := by
  unfold verdict GainVerdict.ofCheck
  split_ifs with h
  · exact fun ω hω h0 => (encloses_of_checkOn h h0 hω).2
  rcases hw : F.findWitness B E (F.checkedPolys E) with _ | ω
  · trivial
  have hf := List.find?_some hw
  simp only [Bool.and_eq_true, pointOk, decide_eq_true_eq, bne_iff_ne, ne_eq] at hf
  obtain ⟨⟨⟨h0, hB⟩, hQ⟩, hv⟩ := hf
  obtain ⟨hre, him, habs, hQd⟩ := F.parts_eval ω
  refine ⟨FreqBand.mem_of_memRat hB, fun h0' => hQ (by
    simpa only [sq, ← Rat.cast_mul, aeval_ratCast, h0', map_zero, Rat.cast_eq_zero] using hQd),
    fun hH => ?_⟩
  refine ImmittanceBounds.not_holds_of_violated hv ?_ ?_ ?_ (hH (by exact_mod_cast h0)) <;>
    simp only [hre, him, habs, sq, ← Rat.cast_mul, aeval_ratCast, Rat.cast_div]

end Immittance

/-! ### Composition of bounds -/

namespace ImmittanceBounds

private theorem forall_merge {x y : Option ℚ} {P : ℚ → Prop} {f : ℚ → ℚ → ℚ}
    (hf : ∀ u v, P u → P v → P (f u v)) (hx : ∀ a ∈ x, P a) (hy : ∀ a ∈ y, P a) :
    ∀ a ∈ x.merge f y, P a := by
  cases x <;> cases y <;> simp_all

private theorem lo_merge {x y : Option ℚ} {t : ℝ} (hx : ∀ a ∈ x, (a : ℝ) ≤ t)
    (hy : ∀ a ∈ y, (a : ℝ) ≤ t) : ∀ a ∈ x.merge max y, (a : ℝ) ≤ t :=
  forall_merge (fun _ _ hu hv => (Rat.cast_max ..).trans_le (max_le hu hv)) hx hy

private theorem hi_merge {x y : Option ℚ} {t : ℝ} (hx : ∀ a ∈ x, t ≤ (a : ℝ))
    (hy : ∀ a ∈ y, t ≤ (a : ℝ)) : ∀ a ∈ x.merge min y, t ≤ (a : ℝ) :=
  forall_merge (fun _ _ hu hv => (le_min hu hv).trans_eq (Rat.cast_min ..).symm) hx hy

private theorem forall_map₂ {x y : Option ℚ} {P Q R : ℚ → Prop} {f : ℚ → ℚ → ℚ}
    (hf : ∀ u v, P u → Q v → R (f u v)) (hx : ∀ a ∈ x, P a) (hy : ∀ b ∈ y, Q b) :
    ∀ c ∈ Option.map₂ f x y, R c := by
  cases x <;> cases y <;> simp_all

private theorem lo_add {x y : Option ℚ} {s t : ℝ} (hx : ∀ a ∈ x, (a : ℝ) ≤ s)
    (hy : ∀ a ∈ y, (a : ℝ) ≤ t) :
    ∀ a ∈ Option.map₂ (fun a b : ℚ => a + b) x y, (a : ℝ) ≤ s + t :=
  forall_map₂ (fun _ _ hu hv => by cast_linarith only [hu, hv]) hx hy

private theorem hi_add {x y : Option ℚ} {s t : ℝ} (hx : ∀ a ∈ x, s ≤ (a : ℝ))
    (hy : ∀ a ∈ y, t ≤ (a : ℝ)) :
    ∀ a ∈ Option.map₂ (fun a b : ℚ => a + b) x y, s + t ≤ (a : ℝ) :=
  forall_map₂ (fun _ _ hu hv => by cast_linarith only [hu, hv]) hx hy

/-- The **tightened** bounds: the modulus is at least `|Re z|` and `|Im z|` and at most
`max |reLo| |reHi| + max |imLo| |imHi|`, and both parts lie in `[-absHi, absHi]`. -/
@[expose] def tighten (E : ImmittanceBounds) : ImmittanceBounds where
  reLo := E.reLo.merge max (E.absHi.map Neg.neg)
  reHi := E.reHi.merge min E.absHi
  imLo := E.imLo.merge max (E.absHi.map Neg.neg)
  imHi := E.imHi.merge min E.absHi
  absLo := (((E.absLo.merge max E.reLo).merge max (E.reHi.map Neg.neg)).merge max E.imLo).merge
    max (E.imHi.map Neg.neg)
  absHi := E.absHi.merge min (Option.map₂ (· + ·)
    (Option.map₂ (fun a b => max |a| |b|) E.reLo E.reHi)
    (Option.map₂ (fun a b => max |a| |b|) E.imLo E.imHi))

private theorem lo_neg {x : Option ℚ} {t : ℝ} (hx : ∀ b ∈ x, t ≤ (b : ℝ)) :
    ∀ a ∈ x.map Neg.neg, (a : ℝ) ≤ -t := by
  cases x <;> simp_all [neg_le_neg_iff]

private theorem hi_rect {x y : Option ℚ} {t : ℝ} (hx : ∀ a ∈ x, (a : ℝ) ≤ t)
    (hy : ∀ b ∈ y, t ≤ (b : ℝ)) : ∀ c ∈ Option.map₂ (fun a b => max |a| |b|) x y, |t| ≤ c :=
  forall_map₂ (fun _ _ hu hv => by
    simpa only [Rat.cast_max, Rat.cast_abs] using abs_le_max_abs_abs hu hv) hx hy

/-- Tightening keeps every value that satisfies the bounds. -/
theorem Holds.tighten {E : ImmittanceBounds} {z : ℂ} (h : E.Holds z) : E.tighten.Holds z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_re_le_norm z)
  obtain ⟨hi1, hi2⟩ := abs_le.1 (abs_im_le_norm z)
  exact ⟨lo_merge h1 fun a ha => (lo_neg h6 a ha).trans hr1,
    hi_merge h2 fun a ha => hr2.trans (h6 a ha),
    lo_merge h3 fun a ha => (lo_neg h6 a ha).trans hi1,
    hi_merge h4 fun a ha => hi2.trans (h6 a ha),
    lo_merge (lo_merge (lo_merge (lo_merge h5 fun a ha => (h1 a ha).trans hr2)
      fun a ha => (lo_neg h2 a ha).trans (neg_le.1 hr1))
      fun a ha => (h3 a ha).trans hi2)
      fun a ha => (lo_neg h4 a ha).trans (neg_le.1 hi1),
    hi_merge h6 fun c hc =>
      (norm_le_abs_re_add_abs_im z).trans (hi_add (hi_rect h1 h2) (hi_rect h3 h4) c hc)⟩

/-- **Bounds of a sum**: rectangular bounds add, `‖z₁ + z₂‖ ≤ absHi₁ + absHi₂`, and
`‖z₁ + z₂‖ ≥ absLo₁ - absHi₂` and `≥ absLo₂ - absHi₁`; then `tighten`. -/
@[expose] def add (E₁ E₂ : ImmittanceBounds) : ImmittanceBounds := tighten {
  reLo := Option.map₂ (· + ·) E₁.reLo E₂.reLo
  reHi := Option.map₂ (· + ·) E₁.reHi E₂.reHi
  imLo := Option.map₂ (· + ·) E₁.imLo E₂.imLo
  imHi := Option.map₂ (· + ·) E₁.imHi E₂.imHi
  absLo := (Option.map₂ (· - ·) E₁.absLo E₂.absHi).merge max
    (Option.map₂ (· - ·) E₂.absLo E₁.absHi)
  absHi := Option.map₂ (· + ·) E₁.absHi E₂.absHi }

private theorem lo_sub {x y : Option ℚ} {s t : ℝ} (hx : ∀ a ∈ x, (a : ℝ) ≤ s)
    (hy : ∀ b ∈ y, t ≤ (b : ℝ)) :
    ∀ a ∈ Option.map₂ (fun a b : ℚ => a - b) x y, (a : ℝ) ≤ s - t :=
  forall_map₂ (fun _ _ hu hv => by cast_linarith only [hu, hv]) hx hy

/-- **Composition for a sum** (series impedances, parallel admittances): if `z₁` and `z₂` satisfy
`E₁` and `E₂`, then `z₁ + z₂` satisfies `E₁.add E₂`. -/
theorem Holds.add {E₁ E₂ : ImmittanceBounds} {z₁ z₂ : ℂ} (h₁ : E₁.Holds z₁) (h₂ : E₂.Holds z₂) :
    (E₁.add E₂).Holds (z₁ + z₂) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
  exact Holds.tighten ⟨by simpa only [add_re] using lo_add a1 b1,
    by simpa only [add_re] using hi_add a2 b2,
    by simpa only [add_im] using lo_add a3 b3,
    by simpa only [add_im] using hi_add a4 b4,
    lo_merge (fun a ha => (lo_sub a5 b6 a ha).trans <|
        sub_le_iff_le_add.2 (by simpa only [add_sub_cancel_right] using norm_sub_le (z₁ + z₂) z₂))
      (fun a ha => (lo_sub b5 a6 a ha).trans <|
        sub_le_iff_le_add.2 (by simpa only [add_sub_cancel_left] using norm_sub_le (z₁ + z₂) z₁)),
    fun b hb => (norm_add_le z₁ z₂).trans (hi_add a6 b6 b hb)⟩

/-- Whether `E` has a positive lower bound on the modulus, `‖z‖ ≥ m > 0`. -/
@[expose] def awayFromZero (E : ImmittanceBounds) : Bool := E.absLo.any fun m => decide (0 < m)

/-- **Bounds of the reciprocal** from a lower bound `‖z‖ ≥ m > 0`: with `t = 1 / ‖z‖²` in
`[p, q]`, `p = 1 / absHi²` (or `0`) and `q = 1 / m²`, `Re z⁻¹ = t Re z` and `Im z⁻¹ = -t Im z`
lie in the interval products, and `1 / absHi ≤ ‖z⁻¹‖ ≤ 1 / m`; then `tighten`. Without a positive
lower bound on the modulus there are no bounds. -/
@[expose] def inv (E : ImmittanceBounds) : ImmittanceBounds :=
  match E.absLo with
  | some m =>
    if 0 < m then
      let p := (E.absHi.map fun H => 1 / (H * H)).getD 0
      let q := 1 / (m * m)
      tighten {
        reLo := E.reLo.map fun a => min (a * p) (a * q)
        reHi := E.reHi.map fun b => max (b * p) (b * q)
        imLo := E.imHi.map fun b => min (-b * p) (-b * q)
        imHi := E.imLo.map fun a => max (-a * p) (-a * q)
        absLo := E.absHi.map fun H => 1 / H
        absHi := some (1 / m) }
    else {}
  | none => {}

private theorem lo_mul_interval {s : Option ℚ} {f : ℚ → ℚ} {x t : ℝ} {p q : ℚ}
    (hx : ∀ u ∈ s, (f u : ℝ) ≤ x) (hp : (0 : ℝ) ≤ p) (hpt : (p : ℝ) ≤ t) (htq : t ≤ q) :
    ∀ a ∈ s.map fun u => min (f u * p) (f u * q), (a : ℝ) ≤ x * t := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := Option.mem_map.1 ha
  push_cast
  rcases le_total 0 (f u : ℝ) with h | h
  · exact (min_le_left _ _).trans (by nlinarith [hx u hu])
  · exact (min_le_right _ _).trans (by nlinarith [hx u hu])

private theorem hi_mul_interval {s : Option ℚ} {f : ℚ → ℚ} {x t : ℝ} {p q : ℚ}
    (hx : ∀ u ∈ s, x ≤ (f u : ℝ)) (hp : (0 : ℝ) ≤ p) (hpt : (p : ℝ) ≤ t) (htq : t ≤ q) :
    ∀ b ∈ s.map fun u => max (f u * p) (f u * q), x * t ≤ (b : ℝ) := fun b hb => by
  obtain ⟨u, hu, rfl⟩ := Option.mem_map.1 hb
  have h := lo_mul_interval (s := s) (f := fun v => -f v) (x := -x)
    (fun v hv => by cast_linarith only [hx v hv]) hp hpt htq _ (Option.mem_map_of_mem _ hu)
  simp only [neg_mul, min_neg_neg, Rat.cast_neg] at h
  linarith

/-- **Composition for the reciprocal** (from `Z` to `Y = 1 / Z`, or back): if `z` satisfies `E`,
then `z⁻¹` satisfies `E.inv`. The bounds `E.inv` are empty unless `E` bounds `‖z‖` below by some
`m > 0` (`awayFromZero`). -/
theorem Holds.inv {E : ImmittanceBounds} {z : ℂ} (h : E.Holds z) : E.inv.Holds z⁻¹ := by
  unfold ImmittanceBounds.inv
  rcases hm : E.absLo with _ | m
  · simp [Holds]
  dsimp only
  split_ifs with hm0
  swap
  · simp [Holds]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hmz : (m : ℝ) ≤ ‖z‖ := h5 m hm
  have hz : 0 < ‖z‖ := (by exact_mod_cast hm0 : (0 : ℝ) < m).trans_le hmz
  set t : ℝ := 1 / ‖z‖ ^ 2
  set p : ℚ := (E.absHi.map fun H => 1 / (H * H)).getD 0
  obtain ⟨hp0, hpt⟩ : (0 : ℝ) ≤ p ∧ (p : ℝ) ≤ t := by
    rcases hH : E.absHi with _ | H
    · simp [p, hH, t]
    · have := h6 H hH
      simp only [p, hH, Option.map_some, Option.getD_some, Rat.cast_div, Rat.cast_one, ← sq,
        Rat.cast_pow, t]
      exact ⟨by positivity, by gcongr⟩
  have htq : t ≤ ((1 / (m * m) : ℚ) : ℝ) := by
    simp only [t, Rat.cast_div, Rat.cast_one, ← sq, Rat.cast_pow]
    gcongr
  have hre : z⁻¹.re = z.re * t := by rw [inv_re, normSq_eq_norm_sq, div_eq_mul_one_div]
  have him : z⁻¹.im = -z.im * t := by rw [inv_im, normSq_eq_norm_sq, div_eq_mul_one_div]
  refine Holds.tighten ⟨hre ▸ lo_mul_interval (f := id) h1 hp0 hpt htq,
    hre ▸ hi_mul_interval (f := id) h2 hp0 hpt htq,
    him ▸ lo_mul_interval (f := Neg.neg) (fun b hb => by cast_linarith only [h4 b hb]) hp0 hpt htq,
    him ▸ hi_mul_interval (f := Neg.neg) (fun a ha => by cast_linarith only [h3 a ha]) hp0 hpt htq,
    fun _ ha => ?_, fun _ hbm => ?_⟩
  · obtain ⟨H, hH, rfl⟩ := Option.mem_map.1 ha
    simpa only [norm_inv, one_div, Rat.cast_inv] using inv_anti₀ hz (h6 H hH)
  · rcases Option.mem_some_iff.1 hbm with rfl
    simpa only [norm_inv, one_div, Rat.cast_inv] using inv_anti₀ (by exact_mod_cast hm0) hmz

end ImmittanceBounds

namespace Immittance

/-- **Series and parallel composition of enclosures**: enclosures of `F` and `G` at `s` give an
enclosure of `F + G` (series impedances or parallel admittances) in `E₁.add E₂`. -/
theorem Encloses.add {F G : Immittance} {E₁ E₂ : ImmittanceBounds} {s : ℂ}
    (h₁ : F.Encloses E₁ s) (h₂ : G.Encloses E₂ s) : (F + G).Encloses (E₁.add E₂) s :=
  ⟨by simpa only [add_def, CoeffList.ofCoeffList_mul, map_mul] using mul_ne_zero h₁.1 h₂.1,
    eval_add h₁.1 h₂.1 ▸ h₁.2.add h₂.2⟩

/-- **The switch between impedance and admittance**: an enclosure of `F` at `s` whose bounds keep
`‖F (s)‖ ≥ m > 0` (`awayFromZero`) gives an enclosure of `F⁻¹` in `E.inv`. -/
theorem Encloses.inv {F : Immittance} {E : ImmittanceBounds} {s : ℂ} (h : F.Encloses E s)
    (hm : E.awayFromZero = true) : F⁻¹.Encloses E.inv s := by
  refine ⟨fun h0 => ?_, eval_inv F s ▸ h.2.inv⟩
  simp only [ImmittanceBounds.awayFromZero, Option.any_eq_true, decide_eq_true_eq] at hm
  obtain ⟨m, hm, hm0⟩ := hm
  have h5 := h.2.2.2.2.2.1 m hm
  rw [inv_den] at h0
  simp only [eval, h0, zero_div, norm_zero] at h5
  cast_linarith only [hm0, h5]

/-- An enclosure moves to an immittance with the same value (`sameAs`) whose denominator is
nonzero at `s`. -/
theorem Encloses.of_sameAs {F G : Immittance} {E : ImmittanceBounds} {s : ℂ}
    (h : F.Encloses E s) (hFG : F.sameAs G = true) (hG : aeval s (ofCoeffList G.den) ≠ 0) :
    G.Encloses E s :=
  ⟨hG, eval_eq_of_sameAs hFG h.1 hG ▸ h.2⟩

end Immittance

/-! ### One-ports from netlist text -/

/-- The **driving-point admittance** of a one-port driven at a voltage-source port, from a model
`S` whose input is the source voltage and whose output is the source's current in the direction of
its element law (minus the current the one-port draws): `Y (s) = -H (s)`. -/
@[expose] noncomputable def drivingPointAdmittance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LTISystem ι (Fin 1) (Fin 1)) (s : ℂ) : ℂ :=
  -S.transferFunction s 0 0

/-- The **driving-point impedance** `Z (s) = -1 / H (s)` of the port of
`drivingPointAdmittance`, which is `1 / Y (s)` (`drivingPointImpedance_eq_inv`). -/
@[expose] noncomputable def drivingPointImpedance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LTISystem ι (Fin 1) (Fin 1)) (s : ℂ) : ℂ :=
  -(S.transferFunction s 0 0)⁻¹

theorem drivingPointImpedance_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LTISystem ι (Fin 1) (Fin 1)) (s : ℂ) :
    drivingPointImpedance S s = (drivingPointAdmittance S s)⁻¹ := by
  rw [drivingPointImpedance, drivingPointAdmittance, inv_neg]

/-- The driving-point admittance of a realization `G` as an immittance: `-num / χ`, from the
Faddeev–LeVerrier numerator and characteristic polynomial. -/
@[expose] def portAdmittance {n : ℕ} (G : RatLTI n 1 1) : Immittance :=
  ⟨CoeffList.neg (G.numCoeffs 0 0), G.charCoeffs⟩

/-- **The admittance of the realization.** If the resolvent check accepts and
`χ (s) = det (s I - A) ≠ 0`, the driving-point admittance at `s` is the value of
`portAdmittance G`. -/
theorem drivingPointAdmittance_eq {n : ℕ} {G : RatLTI n 1 1} (hc : G.resolventOk = true) {s : ℂ}
    (hs : aeval s (ofCoeffList G.charCoeffs) ≠ 0) :
    drivingPointAdmittance G.toSystem s = (portAdmittance G).eval s := by
  simp only [drivingPointAdmittance, G.transferFunction_apply_eq hc hs, Immittance.eval,
    portAdmittance, CoeffList.ofCoeffList_neg, map_neg, neg_div, Fin.val_zero]

/-- **The impedance of the realization**: under the hypotheses of `drivingPointAdmittance_eq`,
the driving-point impedance at `s` is the value of `(portAdmittance G)⁻¹`. -/
theorem drivingPointImpedance_eq {n : ℕ} {G : RatLTI n 1 1} (hc : G.resolventOk = true) {s : ℂ}
    (hs : aeval s (ofCoeffList G.charCoeffs) ≠ 0) :
    drivingPointImpedance G.toSystem s = (portAdmittance G)⁻¹.eval s := by
  rw [drivingPointImpedance_eq_inv, drivingPointAdmittance_eq hc hs, Immittance.eval_inv]

/-- **No pole on the band**: the resolvent check, `0 ≤ B.lo`, and no root of
`gainDen = |χ (i ω)|²` for `ω²` in the band. -/
@[expose] def poleFreeOn {n : ℕ} (G : RatLTI n 1 1) (B : FreqBand) : Bool :=
  G.resolventOk && decide (0 ≤ B.lo) && rootFreeOn G.gainDen (B.lo * B.lo) B.sqHi

/-- An accepted `poleFreeOn` gives the resolvent check and `χ (i ω) ≠ 0` on the band. -/
theorem charCoeffs_ne_zero_of_poleFreeOn {n : ℕ} {G : RatLTI n 1 1} {B : FreqBand}
    (h : poleFreeOn G B = true) {ω : ℝ} (hω : B.Mem ω) :
    G.resolventOk = true ∧ aeval ((ω : ℂ) * I) (ofCoeffList G.charCoeffs) ≠ 0 := by
  simp only [poleFreeOn, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun h0 => eval_ne_zero_of_rootFreeOn h.2 (FreqBand.sq_mem_bandSet h.1.2 hω) ?_⟩
  rw [eval_map_algebraMap, RatLTI.gainDen, ← normSq_aeval, h0, map_zero]

/-- **Bounds on the driving-point admittance of a realization**: if the resolvent check and the
band check of `portAdmittance G` accept `E`, then at every `ω ≥ 0` of the band the
driving-point admittance at `i ω` satisfies `E`. The band check already rules out a root of the
denominator `χ` of `portAdmittance G` on the band, so `poleFreeOn` is not needed. -/
theorem drivingPointAdmittance_holds {n : ℕ} {G : RatLTI n 1 1} {B : FreqBand}
    {E : ImmittanceBounds} (hc : G.resolventOk = true)
    (h : (portAdmittance G).checkOn B E = true) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    E.Holds (drivingPointAdmittance G.toSystem (ω * I)) := by
  obtain ⟨hs, hE⟩ := Immittance.encloses_of_checkOn h h0 hω
  exact drivingPointAdmittance_eq hc hs ▸ hE

/-- **Bounds on the driving-point impedance of a realization**: if `poleFreeOn` accepts and the
band check of `(portAdmittance G)⁻¹` accepts `E`, then at every `ω ≥ 0` of the band the
driving-point impedance at `i ω` satisfies `E`. Here `poleFreeOn` is needed: the band check sees
only the denominator `-num` of `(portAdmittance G)⁻¹`, not `χ`. -/
theorem drivingPointImpedance_holds {n : ℕ} {G : RatLTI n 1 1} {B : FreqBand}
    {E : ImmittanceBounds} (hG : poleFreeOn G B = true)
    (h : (portAdmittance G)⁻¹.checkOn B E = true) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    E.Holds (drivingPointImpedance G.toSystem (ω * I)) := by
  obtain ⟨hc, hs⟩ := charCoeffs_ne_zero_of_poleFreeOn hG hω
  exact drivingPointImpedance_eq hc hs ▸ (Immittance.encloses_of_checkOn h h0 hω).2

/-- **Composed bounds on the driving-point impedance of a realization.** If an immittance `F`
(for example a ladder built from its sections with `+` and `⁻¹`) encloses its value at `i ω` in
`E`, has the value of `(portAdmittance G)⁻¹` (`sameAs`), and on the band `G` has no pole
(`poleFreeOn`), then the driving-point impedance at `i ω` satisfies `E`. The denominator `-num` of
`(portAdmittance G)⁻¹` needs no separate check: `F.num · (-num) = χ · F.den` at `i ω`, and the
right side is nonzero. -/
theorem drivingPointImpedance_holds_of_sameAs {n : ℕ} {G : RatLTI n 1 1} {B : FreqBand}
    {F : Immittance} {E : ImmittanceBounds} (hG : poleFreeOn G B = true)
    (hF : F.sameAs (portAdmittance G)⁻¹ = true) {ω : ℝ} (hω : B.Mem ω)
    (hE : F.Encloses E (ω * I)) :
    E.Holds (drivingPointImpedance G.toSystem (ω * I)) := by
  obtain ⟨hc, hs⟩ := charCoeffs_ne_zero_of_poleFreeOn hG hω
  exact drivingPointImpedance_eq hc hs ▸ (hE.of_sameAs hF fun h0 =>
    mul_ne_zero hs hE.1 (by
      have h := (Immittance.sameAs_aeval hF ((ω : ℂ) * I)).symm
      rwa [h0, mul_zero, Immittance.inv_num] at h)).2

end Cslib.Electrical
