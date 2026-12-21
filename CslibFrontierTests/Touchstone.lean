/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.Touchstone
import CslibFrontier.Languages.Electrical.ScatteringChecks
import CslibFrontier.Languages.Electrical.ScatteringStability

/-! # Touchstone files and point checks on constructed scattering data

Every file here is constructed for these tests; none is a measurement, and none is copied from a
vendor or from the LibreVNA repository. Every check is a `decide +kernel` evaluation, from the
text of the file to the verdict.

* **A 3 dB pad** (`padText`, two ports, `RI`, three points): read exactly, printed and read back
  (`Cslib.Electrical.Touchstone.parse_print`); passive at every point, so `‖S v‖ ≤ ‖v‖` for every
  `v` (`pad_contracts`) and every port behaviour it describes absorbs power (`pad_absorbs`);
  exactly reciprocal.
* **A band-pass-like two-port** (`bpfText`, five points): passive at three points and **not
  passive at the points `395 MHz` and `400 MHz`**, where `‖S‖` is about `1.008` and `1.0006`
  (untrusted floating-point estimates); the kernel finds a vector `v` with `‖v‖ < ‖S v‖` at each
  (`bpf_not_passive`). At `410 MHz`, `S₁₂` and `S₂₁` differ by about `0.0045`: reciprocity holds
  within `0.01` at every point and fails within `0.003` exactly at that point, for the pair
  `(0, 1)` (`bpf_nonreciprocal`). Since that point is asymmetric, it also pins the two-port
  entry order `N11 N21 N12 N22` (`bpf_entry_order`).
* **A resistive three-way splitter** (`splitText`, three ports, `S = [[0, 1/2, 1/2], …]`): its
  printed text shows the row layout of three-port files. It is passive with `‖S‖ = 1`, a
  singular boundary case that the elimination still settles (pivots `1/2`, `3/8`, `0`); its gain
  lies in `[1/2, 1]` (`‖S v‖² ≥ ‖v‖² / 4`). The tolerance check `‖S v‖² ≤ 0.99 ‖v‖²` fails with a
  computed witness; `‖S v‖² ≥ ‖v‖² / 2` is left `undecided` by the elimination (a zero pivot above
  a nonzero column) and refuted by a supplied witness.
* **An asymmetric three-port** (`asymText`, every entry distinct), read through `parse`: its
  lines are the rows of `S` (`asym_entry_order`).
* **A lossless two-port** `[[0.6, 0.8 i], [0.8 i, 0.6]]`: `Sᴴ S = 1` exactly, and lossless within
  `1 %` by the two gain checks.
* **A constructed amplifier** (`ampText`, `DB`, three points `10 MHz` apart, gain about
  `15 dB`): unconditionally stable with margin at every point (`|Γ_in|, |Γ_out| ≤ 3/5` for every
  passive termination, so `μ, μ′ ≥ 5/3`; `amp_points`, `amp_one_lt_mu`) and, with margin `2/3`,
  on every segment of the real/imaginary linear interpolant (`amp_segments`). Floating point
  (untrusted) gives `μ ≈ 1.70` and `μ′ ≈ 1.85` at the points.
* **A potentially unstable two-port** (`oscText`, `DB`, one point, `|S₁₁| ≈ 0.89`,
  `|S₂₁| ≈ 3.2`): the stability check fails, and the passive load `Γ = 4/5 + 3/5 i` gives
  `|Γ_in| > 1` for every matrix in the enclosure (`osc_unstable`; about `2.6` in floating point).
* **The format**: comments, case, an option word attached to `#`, the defaults (`GHz`, `MA`,
  `R 50`), a leading `.` in a number, and the rejections (`Z` parameters, a second option line,
  `1.`, an incomplete point, decreasing frequencies, a missing option line).

Time: the whole file takes about `33 s` (`lake env lean`, one thread), most of it in the
`decide +kernel` checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Touchstone

open Cslib.Electrical Cslib.Electrical.Touchstone Cslib.LinearAlgebra Matrix

/-- The error of a reading, if any. -/
def errorOf : Except String File → Option String
  | .error e => some e
  | .ok _ => none

/-! ### A pad -/

/-- A constructed `RI` file of a 3 dB pad with small reflections. -/
def padText : String := "! Constructed data, not a measurement: a 3 dB pad.
# GHz S RI R 50
! freq ReS11 ImS11 ReS21 ImS21 ReS12 ImS12 ReS22 ImS22
1.0 0.012 -0.003 0.707 -0.050 0.707 -0.050 0.011 -0.004
2.0 0.015 -0.008 0.703 -0.099 0.703 -0.099 0.013 -0.009
3.0 0.019 -0.014 0.696 -0.148 0.696 -0.148 0.017 -0.015 ! last point
"

/-- The pad, as read. -/
def padFile : File where
  ports := 2
  unit := .ghz
  format := .ri
  z0 := 50
  points := [
    ⟨1, [0.012, -0.003, 0.707, -0.050, 0.707, -0.050, 0.011, -0.004]⟩,
    ⟨2, [0.015, -0.008, 0.703, -0.099, 0.703, -0.099, 0.013, -0.009]⟩,
    ⟨3, [0.019, -0.014, 0.696, -0.148, 0.696, -0.148, 0.017, -0.015]⟩]

theorem padText_parse : parse 2 padText = .ok padFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The printed pad is read back. -/
theorem pad_roundTrip : parse 2 (print padFile) = .ok padFile :=
  parse_print (F := padFile) (by decide +kernel)

theorem pad_passive : ∀ k < 3, passivityVerdict (padFile.riMatrix k) = .pass := by
  decide +kernel

theorem pad_reciprocal : ∀ k < 3, nonReciprocalPairs 0 (padFile.riMatrix k) = [] := by
  decide +kernel

/-- **The pad contracts** at every listed point: `‖S v‖ ≤ ‖v‖`. -/
theorem pad_contracts {k : ℕ} (hk : k < 3) (v : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (padFile.sParam k *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [← File.map_riMatrix rfl]
  exact (norm_mulVec_le_of_passivityVerdict (pad_passive k hk)).2 v

/-- **The pad absorbs power** at every listed point: every port behaviour that its scattering
matrix describes, for the reference impedance `50 Ω`, has `Re (Iᴴ V) ≥ 0`. -/
theorem pad_absorbs {k : ℕ} (hk : k < 3) (V I : Fin 2 → ℂ)
    (h : SatisfiesScattering ((50 : ℝ) : ℂ) (padFile.sParam k) V I) :
    0 ≤ (star I ⬝ᵥ V).re := by
  rw [← File.map_riMatrix rfl] at h
  exact (posSemidef_one_sub_iff_re_nonneg (by norm_num) _).1
    (norm_mulVec_le_of_passivityVerdict (pad_passive k hk)).1 V I h

/-- The pad is exactly reciprocal. -/
theorem pad_symm {k : ℕ} (hk : k < 3) (i j : Fin 2) :
    padFile.sParam k i j = padFile.sParam k j i := by
  rw [← File.map_riMatrix rfl]
  have := norm_sub_le_of_nonReciprocalPairs_eq_nil le_rfl (pad_reciprocal k hk) i j
  rw [Rat.cast_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-! ### A band-pass-like two-port with two non-passive points -/

/-- A constructed `RI` file with two points where `‖S‖ > 1`. -/
def bpfText : String := "! Constructed data, not a measurement.
# MHz S RI R 50
390 0.80 -0.40 0.20 0.35 0.20 0.35 0.78 -0.42
395 0.48 0.36 -0.486 0.648 -0.486 0.648 0.48 0.36
400 0.05 0.02 0.30 -0.93 0.30 -0.93 0.04 -0.03
405 0.40 -0.50 -0.55 -0.47 -0.55 -0.47 0.42 -0.49
410 0.70 0.45 -0.30 0.45 -0.304 0.452 0.69 0.46
"

/-- The band-pass-like file, as read. -/
def bpfFile : File where
  ports := 2
  unit := .mhz
  format := .ri
  z0 := 50
  points := [
    ⟨390, [0.80, -0.40, 0.20, 0.35, 0.20, 0.35, 0.78, -0.42]⟩,
    ⟨395, [0.48, 0.36, -0.486, 0.648, -0.486, 0.648, 0.48, 0.36]⟩,
    ⟨400, [0.05, 0.02, 0.30, -0.93, 0.30, -0.93, 0.04, -0.03]⟩,
    ⟨405, [0.40, -0.50, -0.55, -0.47, -0.55, -0.47, 0.42, -0.49]⟩,
    ⟨410, [0.70, 0.45, -0.30, 0.45, -0.304, 0.452, 0.69, 0.46]⟩]

theorem bpfText_parse : parse 2 bpfText = .ok bpfFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The verdicts at the five points: `pass` at `390`, `405` and `410 MHz`, `fail` with a
witness at `395` and `400 MHz`. -/
theorem bpf_verdicts :
    (∀ k ∈ [0, 3, 4], passivityVerdict (bpfFile.riMatrix k) = .pass) ∧
      ∀ k ∈ [1, 2], (passivityVerdict (bpfFile.riMatrix k)).isFail = true := by
  decide +kernel

/-- **Not passive at `395 MHz` and `400 MHz`**: a vector is amplified. -/
theorem bpf_not_passive {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∃ v : Fin 2 → ℂ, ‖WithLp.toLp 2 v‖ < ‖WithLp.toLp 2 (bpfFile.sParam k *ᵥ v)‖ := by
  rw [← File.map_riMatrix rfl]
  exact exists_norm_lt_of_passivityVerdict (bpf_verdicts.2 k (by rcases hk with rfl | rfl <;> simp))

/-- Reciprocity within `0.01` at every point, and within `0.003` everywhere except at `410 MHz`,
where the pair `(0, 1)` violates it. -/
theorem bpf_reciprocity :
    (∀ k < 5, nonReciprocalPairs (1 / 100) (bpfFile.riMatrix k) = []) ∧
      (∀ k < 4, nonReciprocalPairs (3 / 1000) (bpfFile.riMatrix k) = []) ∧
      nonReciprocalPairs (3 / 1000) (bpfFile.riMatrix 4) = [(⟨0, by decide⟩, ⟨1, by decide⟩)] := by
  decide +kernel

/-- At `410 MHz`, `S₁₂` and `S₂₁` differ by more than `0.003`. -/
theorem bpf_nonreciprocal :
    |((3 / 1000 : ℚ) : ℝ)| < ‖bpfFile.sParam 4 ⟨0, by decide⟩ ⟨1, by decide⟩ -
      bpfFile.sParam 4 ⟨1, by decide⟩ ⟨0, by decide⟩‖ := by
  rw [← File.map_riMatrix rfl]
  exact lt_norm_sub_of_mem_nonReciprocalPairs (by rw [bpf_reciprocity.2.2]; simp)

/-- **The two-port entry order** `N11 N21 N12 N22`: at `410 MHz` the line lists
`S₂₁ = -0.30 + 0.45 i` before `S₁₂ = -0.304 + 0.452 i`, and the reader puts them in that order.
With the order swapped this would fail, while the symmetric checks above would not notice. -/
theorem bpf_entry_order :
    let S : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0) := bpfFile.riMatrix 4
    S 1 0 = ⟨-0.30, 0.45⟩ ∧ S 0 1 = ⟨-0.304, 0.452⟩ := by
  decide +kernel

/-! ### A three-port -/

/-- The resistive three-way splitter at one frequency. -/
def splitFile : File where
  ports := 3
  unit := .hz
  format := .ri
  z0 := 50
  points := [⟨1000000, [0, 0, 0.5, 0, 0.5, 0, 0.5, 0, 0, 0, 0.5, 0, 0.5, 0, 0.5, 0, 0, 0]⟩]

/-- Its printed text: one line per matrix row, the frequency in front of the first. -/
def splitText : String := "# Hz S RI R 50
1000000 0 0 5e-1 0 5e-1 0
5e-1 0 0 0 5e-1 0
5e-1 0 5e-1 0 0 0
"

theorem split_print : print splitFile = splitText := by decide +kernel

theorem splitText_parse : parse 3 splitText = .ok splitFile := by
  rw [← split_print]
  exact parse_print (F := splitFile) (by decide +kernel)

/-- Passive (a singular boundary case: `‖S‖ = 1`, pivots `1/2`, `3/8`, `0`), with gain at least
`1/2`; the tolerance check `‖S v‖² ≤ 0.99 ‖v‖²` fails with a computed witness. The check
`‖S v‖² ≥ ‖v‖² / 2` is `undecided`: the elimination of `Sᴴ S - 1/2` meets a zero pivot above a
nonzero column. -/
theorem split_verdicts :
    passivityVerdict (splitFile.riMatrix 0) = .pass ∧
      gainGeVerdict (1 / 4) (splitFile.riMatrix 0) = .pass ∧
      (gainLeVerdict (99 / 100) (splitFile.riMatrix 0)).isFail = true ∧
      gainGeVerdict (1 / 2) (splitFile.riMatrix 0) = .undecided := by
  decide +kernel

/-- A supplied witness settles the undecided check: `v = (1, -1, 0)` has `‖S v‖² < ‖v‖² / 2`. -/
theorem split_gain_ge_half_fails :
    ‖WithLp.toLp 2 (splitFile.sParam 0 *ᵥ (⇑toComplex ∘ gaussVec (n := 3) [1, -1, 0]))‖ ^ 2 <
      (1 / 2 : ℚ) * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := 3) [1, -1, 0])‖ ^ 2 := by
  rw [← File.map_riMatrix rfl]
  exact sq_norm_lt_of_gainGeWitness (by decide +kernel)

/-- The splitter attenuates every incident wave by at most `6 dB` in power (`10 log₁₀ 4 ≈ 6.02 dB`):
`‖v‖² / 4 ≤ ‖S v‖²`. -/
theorem split_gain_ge (v : Fin 3 → ℂ) :
    (1 / 4 : ℚ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (splitFile.sParam 0 *ᵥ v)‖ ^ 2 := by
  rw [← File.map_riMatrix rfl]
  exact le_sq_norm_mulVec_of_gainGeVerdict split_verdicts.2.1 v

/-- An asymmetric three-port at one frequency, every entry distinct: the real part of `S i j`
is `0.ij` (ports numbered from `1`). -/
def asymText : String := "# Hz S RI R 50
1000 0.11 0 0.12 0 0.13 0
0.21 0 0.22 0 0.23 0
0.31 0 0.32 0 0.33 -0.01
"

/-- The asymmetric three-port, as read. -/
def asymFile : File :=
  ⟨3, .hz, .ri, 50, [⟨1000, [0.11, 0, 0.12, 0, 0.13, 0, 0.21, 0, 0.22, 0, 0.23, 0,
    0.31, 0, 0.32, 0, 0.33, -0.01]⟩]⟩

theorem asymText_parse : parse 3 asymText = .ok asymFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **Row-major order for `n ≥ 3`**: the `k`-th line of a point is row `k` of `S`, so
`S₁₂ = 0.12`, `S₂₁ = 0.21`, `S₂₃ = 0.23`, `S₃₂ = 0.32`, `S₁₃ = 0.13`, `S₃₁ = 0.31`. -/
theorem asym_entry_order :
    let S : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℚ (-1) 0) := asymFile.riMatrix 0
    S 0 1 = ⟨0.12, 0⟩ ∧ S 1 0 = ⟨0.21, 0⟩ ∧ S 1 2 = ⟨0.23, 0⟩ ∧ S 2 1 = ⟨0.32, 0⟩ ∧
      S 0 2 = ⟨0.13, 0⟩ ∧ S 2 0 = ⟨0.31, 0⟩ ∧ S 2 2 = ⟨0.33, -0.01⟩ := by
  decide +kernel

/-! ### A lossless two-port -/

/-- A lossless, reciprocal two-port at one frequency. -/
def losslessText : String := "# GHz S RI
5 0.6 0 0 0.8 0 0.8 0.6 0
"

/-- The lossless two-port, as read (default reference resistance `50 Ω`). -/
def losslessFile : File := ⟨2, .ghz, .ri, 50, [⟨5, [0.6, 0, 0, 0.8, 0, 0.8, 0.6, 0]⟩]⟩

theorem losslessText_parse : parse 2 losslessText = .ok losslessFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

theorem lossless_verdicts :
    (losslessFile.riMatrix 0)ᴴ * losslessFile.riMatrix 0 = 1 ∧
      gainLeVerdict (101 / 100) (losslessFile.riMatrix 0) = .pass ∧
      gainGeVerdict (99 / 100) (losslessFile.riMatrix 0) = .pass := by
  decide +kernel

/-! ### Unconditional stability with margins -/

/-- A constructed `DB` file of an amplifier, three points `10 MHz` apart. -/
def ampText : String := "! Constructed data, not a measurement: an amplifier.
# GHz S DB R 50
! freq dbS11 angS11 dbS21 angS21 dbS12 angS12 dbS22 angS22
1.00 -15 -60 15 150 -25 20 -12 -45
1.01 -15.1 -61 14.98 149 -25 19.5 -12.1 -46
1.02 -15.2 -62 14.96 148 -25 19 -12.2 -47
"

/-- The amplifier, as read. -/
def ampFile : File where
  ports := 2
  unit := .ghz
  format := .db
  z0 := 50
  points := [
    ⟨1, [-15, -60, 15, 150, -25, 20, -12, -45]⟩,
    ⟨1.01, [-15.1, -61, 14.98, 149, -25, 19.5, -12.1, -46]⟩,
    ⟨1.02, [-15.2, -62, 14.96, 148, -25, 19, -12.2, -47]⟩]

theorem ampText_parse : parse 2 ampText = .ok ampFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The frequency of point `k` of the amplifier, in GHz. -/
def ampFreq (k : ℕ) : ℚ := (ampFile.points.getD k ⟨0, []⟩).freq

theorem amp_checks :
    (∀ k < 3, TwoPort.stabilityCheck (3 / 5) (ampFile.boxes .default k) = true) ∧
    (∀ k < 2, ampFreq k < ampFreq (k + 1) ∧
      TwoPort.stabilityCheck (2 / 3)
        (Matrix.of fun i j => (ampFile.boxes .default k i j).hull
          (ampFile.boxes .default (k + 1) i j)) = true) := by
  decide +kernel

/-- **The amplifier is unconditionally stable at its points**, with `|Γ_in|, |Γ_out| ≤ 3/5`
for every passive termination. -/
theorem amp_points {k : ℕ} (hk : k < 3) : TwoPort.StableWithin (3 / 5 : ℚ) (ampFile.sParam k) :=
  TwoPort.stableWithin_of_stabilityCheck (amp_checks.1 k hk) (File.memMatrix_boxes _ _ _)

/-- **Both Edwards–Sinsky factors exceed `1`** at every point: `μ, μ′ ≥ 5/3`. -/
theorem amp_one_lt_mu {k : ℕ} (hk : k < 3) :
    1 < TwoPort.mu (ampFile.sParam k) ∧ 1 < TwoPort.muPrime (ampFile.sParam k) := by
  have hne (i j : Fin 2) : ampFile.sParam k i j ≠ 0 := by
    simp only [File.sParam, show ampFile.format = .db from rfl, Format.value]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by norm_num) _).ne')
      (Complex.exp_ne_zero _)
  have h := (amp_points hk).inv_le_mu (mul_ne_zero (hne 0 1) (hne 1 0))
  norm_num at h
  exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_lt_of_le (by norm_num) h.2⟩

/-- **The amplifier is unconditionally stable between its points** for linear interpolation of
real and imaginary parts: `|Γ_in|, |Γ_out| ≤ 2/3` for every passive termination at every
frequency of each segment. -/
theorem amp_segments {k : ℕ} (hk : k < 2) {f : ℝ} (hl : (ampFreq k : ℝ) ≤ f)
    (hu : f ≤ ampFreq (k + 1)) {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) :
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      riInterp (ampFreq k) (ampFreq (k + 1)) (ampFile.sParam k) (ampFile.sParam (k + 1)) f
    ‖TwoPort.terminate S Γ‖ ≤ 2 / 3 ∧
      ‖TwoPort.terminate (S.submatrix Fin.rev Fin.rev) Γ‖ ≤ 2 / 3 := by
  have hc := amp_checks.2 k hk
  have h := TwoPort.stableWithin_riInterp_of_stabilityCheck (q := 2 / 3) hc.2
    (File.memMatrix_boxes _ _ _) (File.memMatrix_boxes _ _ _) (by exact_mod_cast hc.1) hl hu
  exact ⟨(h.norm_terminate_le hΓ).trans_eq (by norm_num),
    (h.norm_terminate_rev_le hΓ).trans_eq (by norm_num)⟩

/-- A constructed `DB` file of a potentially unstable two-port: high input reflection and gain. -/
def oscText : String := "! Constructed data, not a measurement: a potentially unstable two-port.
# GHz S DB R 50
1.0 -1 -60 10 120 -15 30 -2 -30
"

/-- The two-port, as read. -/
def oscFile : File := ⟨2, .ghz, .db, 50, [⟨1, [-1, -60, 10, 120, -15, 30, -2, -30]⟩]⟩

theorem oscText_parse : parse 2 oscText = .ok oscFile :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

theorem osc_checks : TwoPort.stabilityCheck 1 (oscFile.boxes .default 0) = false ∧
    TwoPort.unstableLoad (oscFile.boxes .default 0) ⟨4 / 5, 3 / 5⟩ = true := by
  decide +kernel

/-- **The passive load `4/5 + 3/5 i` makes the two-port reflect more than it receives** at its
input: `|Γ_in| > 1`. -/
theorem osc_unstable :
    1 < ‖TwoPort.terminate (oscFile.sParam 0) (toComplex ⟨4 / 5, 3 / 5⟩)‖ :=
  (TwoPort.lt_norm_terminate_of_unstableLoad osc_checks.2 (File.memMatrix_boxes _ _ _)).2

/-! ### The format -/

/-- Comments, case, an option word attached to `#`, a leading `.`, and reordered options. -/
example : parse 1 "!c\n\n#ghz ri r 75 s ! options\n1 .5 -0.25\n2 -.5 1e-1\n" =
    .ok ⟨1, .ghz, .ri, 75, [⟨1, [0.5, -0.25]⟩, ⟨2, [-0.5, 0.1]⟩]⟩ :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The defaults: `GHz`, `S`, `MA`, `R 50`. -/
example : parse 1 "#\n2.000 0.894 -12.136\n" = .ok ⟨1, .ghz, .ma, 50, [⟨2, [0.894, -12.136]⟩]⟩ :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- `DB` data: the magnitude of `-6 dB` at `0°` is `10^(-6/20)`. -/
example : (File.sParam ⟨1, .mhz, .db, 50, [⟨100, [-6, 0]⟩]⟩ 0) 0 0 =
    (((10 : ℝ) ^ ((-6 : ℚ) / 20 : ℝ) : ℝ) : ℂ) := by
  simp [File.sParam, Point.pair, entryIndex, Format.value]

example : errorOf (parse 2 "# GHz Z RI R 50\n1 0 0 0 0 0 0 0 0\n") =
    some "unsupported option: Z" := by
  decide +kernel

example : errorOf (parse 1 "# GHz S RI R 50\n# MHz\n1 0 0\n") = some "malformed number" := by
  decide +kernel

example : errorOf (parse 1 "# GHz S RI R 50\n1. 0 0\n") = some "malformed number" := by
  decide +kernel

example : errorOf (parse 2 "# GHz S RI R 50\n1 0 0 0 0 0 0 0\n") =
    some "incomplete frequency point" := by
  decide +kernel

example : errorOf (parse 1 "# GHz S RI R 50\n2 0 0\n1 0 0\n") =
    some "frequencies not nonnegative and increasing" := by
  decide +kernel

example : errorOf (parse 1 "1 0 0\n") = some "the first line must be the option line" := by
  decide +kernel

example : errorOf (parse 1 "# GHz S RI R 0\n1 0 0\n") =
    some "nonpositive reference resistance" := by
  decide +kernel

end CslibFrontierTests.Touchstone
