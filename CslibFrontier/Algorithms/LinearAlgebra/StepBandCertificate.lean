/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.DescriptorCertificate
public import CslibFrontier.Foundations.Analysis.ODE.StepResponse
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.List.GetD

/-!
# Kernel-checked step-response bands

A *band* (`Cslib.LinearAlgebra.StepBand`) is a list of rows `(tₖ, loₖ, hiₖ)` with rational
entries and `t₀ = 0`. Row `k < N` claims `loₖ ≤ y t ≤ hiₖ` on `[tₖ, tₖ₊₁]`, and the last row
claims it on `[t_N, ∞)` (`Cslib.LinearAlgebra.StepBand.Encloses`). Read as piecewise-constant
functions (`StepBand.lo`, `StepBand.hi`: the bounds of the row in force), it encloses `y` on
`[0, ∞)` (`StepBand.Encloses.lo_le_and_le_hi`). Claims an engineer reads from a step response are
checked on the band alone: a bound on the response (`StepBand.maxLe`, for overshoot), settling
within `ε` of a value from a stated time on (`StepBand.settles`), and the enclosure at each row's
time (`StepBand.Encloses.mem_rows`, for a lower bound on the peak).

`Cslib.LinearAlgebra.StepBandCert.check` checks a band for the step response
`Cslib.ForMathlib.LTISystem.stepResponse` of a rational model `G` (`Cslib.LinearAlgebra.RatLTI`,
no direct feedthrough) to the constant input `v`, at output `o`. An untrusted tool supplies:

* a decay certificate (`Cslib.LinearAlgebra.DecayCert`) with matrix `P`, rate `α` and output gain
  `γ` (`Cᵀ C ⪯ γ P`), and a rational `g ≥ 0` with `γ ≤ g²`;
* the final state `x∞`, checked exactly: `A x∞ + B v = 0`. The step response is then
  `C x∞ + C z t` with `z t = exp (t A) (-x∞)` (`Cslib.ForMathlib.LTISystem.stepResponse_eq`);
* for each grid time `tₖ`, a center `cₖ` (rounded, for instance to dyadic rationals), a radius
  `rₖ` and a slope bound `sₖ`.

The checker proves by induction that `‖z tₖ - cₖ‖_P ≤ rₖ`, where `‖w‖_P = √(wᵀ P w)`. It starts
from `c₀ = -x∞` and `r₀ ≥ 0`. For a step `h = tₖ₊₁ - tₖ > 0` it computes exactly the Taylor sum
`T = ∑_{j < K} (h ^ j / j!) A ^ j cₖ` and the first omitted term `q = (h ^ K / K!) A ^ K cₖ`, and
checks `2 (dᵀ P d + qᵀ P q) ≤ (rₖ₊₁ - rₖ)²` for `d = T - cₖ₊₁`. This suffices: the flow does
not increase `‖·‖_P` (`Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_le`), the Taylor
remainder is at most `‖q‖_P` (`Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`),
and `d` is the rounding error. The output at `tₖ` then lies within `g rₖ` of `C (x∞ + cₖ)`.

Between grid points the derivative of `y` is `C A z t = C exp (t A) (B v)`, so the decay
certificate bounds it by `√(γ e^{-2 α tₖ} (B v)ᵀ P (B v)) ≤ sₖ` on `[tₖ, ∞)`; the check uses
`Real.expLower`, a rational lower bound for `e^{2 α tₖ}`. The row bounds must contain both endpoint
enclosures widened by `sₖ h / 2`. After `t_N`, `|y t - C x∞| ≤ g ‖z t‖_P ≤ g (‖c_N‖_P + r_N)`,
checked through squares.

Every check is exact rational arithmetic that the kernel evaluates (`decide +kernel`). The
soundness theorem `Cslib.LinearAlgebra.StepBandCert.encloses` states the band for the step
response of `G.toSystem`, and `Cslib.LinearAlgebra.StepBandCert.tendsto_stepResponse` that the
response tends to the rational final value `C x∞`. A rejected certificate proves nothing.
The checks are stated once, as lists of named checks (`StepBandCert.headChecks`,
`StepBandCert.rowChecks`, `StepBandCert.stepChecks`, `StepBandCert.tailChecks`) and checks of
one row (`StepBand.settlesRow`, `StepBand.maxLeRow`). The checker runs them in order and stops
at the first failure; each comparison is computed only when its check runs, under kernel and
compiled evaluation alike. The tactic `decide_step_band` walks the same lists, with the names
stored in them, to say which check rejects a claim.

**Integer steps.** Exact rational Taylor sums normalize every intermediate rational. The integer
check `Cslib.LinearAlgebra.StepBandCert.rowsOkZ` takes `A = Â / a` and `P = P̂ / p`
(`StepBandCert.IntData`) and centers `ĉ / D` (`StepBandCert.GridPointZ`) with `Â`, `P̂`, `ĉ`
integer, and runs the Taylor recurrence on integer vectors over the shared denominator
`K! eᴷ D` (`Cslib.LinearAlgebra.taylorZ`, `Cslib.LinearAlgebra.tayOkZ`), so the kernel does
integer multiply-adds. `Cslib.LinearAlgebra.StepBandCert.rowsOk_of_rowsOkZ` turns accepted
integer rows into accepted rational rows, so `StepBandCert.encloses` applies unchanged.

## Main definitions

* `Cslib.LinearAlgebra.BandRow`, `Cslib.LinearAlgebra.StepBand`, `StepBand.spans`,
  `StepBand.lo`, `StepBand.hi`, `StepBand.Encloses`, `StepBand.maxLe`, `StepBand.settles`, and
  their checks of one row, `StepBand.maxLeRow` and `StepBand.settlesRow`.
* `Cslib.LinearAlgebra.StepBandCert`, `Cslib.LinearAlgebra.StepBandCert.check`, with its checks
  before the rows (`StepBandCert.headChecks`), of the rows (`StepBandCert.RowCheck`,
  `StepBandCert.rowChecks`), and of a step and of the last row (`StepBandCert.Comparison`,
  `StepBandCert.Check`, `StepBandCert.stepChecks`, `StepBandCert.tailChecks`).
* `Cslib.LinearAlgebra.taylorZ`, `Cslib.LinearAlgebra.tayOkZ`: the integer Taylor recurrence
  and check over shared denominators, built on the integer row computations of `RowMatrix.lean`
  (`rowsMulVec`, `quadForm` and `zLin` at `ℤ`); `Cslib.LinearAlgebra.StepBandCert.stepOkZ`,
  `Cslib.LinearAlgebra.StepBandCert.rowsOkZ`.

## Main results

* `Cslib.LinearAlgebra.taylorStep_nrm_le`: one Taylor step in the energy norm, for any curve
  `exp (t A) z`, and `Cslib.LinearAlgebra.abs_output_le_nrm`: the output in that norm. The
  step-band checker and other enclosures of free responses use them.
* `Cslib.LinearAlgebra.StepBand.Encloses.lo_le_and_le_hi`,
  `Cslib.LinearAlgebra.StepBand.Encloses.le_of_maxLe`,
  `Cslib.LinearAlgebra.StepBand.Encloses.abs_sub_le_of_settles`,
  `Cslib.LinearAlgebra.StepBand.Encloses.mem_rows`.
* `Cslib.LinearAlgebra.StepBandCert.encloses`,
  `Cslib.LinearAlgebra.StepBandCert.tendsto_stepResponse`.
* `Cslib.LinearAlgebra.StepBandCert.rowsOk_eq_all`: the rows are checked as the diagnostics
  list them.
* `Cslib.LinearAlgebra.taylorZ_spec`, `Cslib.LinearAlgebra.tayOkZ_sound`,
  `Cslib.LinearAlgebra.StepBandCert.stepOk_of_stepOkZ`,
  `Cslib.LinearAlgebra.StepBandCert.rowsOk_of_rowsOkZ`: soundness of the integer steps.
-/

public section

open Set Matrix NormedSpace Filter Topology Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (dotProduct_mulVec_exp_smul_le dotProduct_mulVec_exp_smul_sub_sum_le)
open Cslib.ForMathlib.Matrix.PosSemidef (exists_dotProduct_mulVec_eq_norm_sq)
open Cslib.ForMathlib.LTISystem (stepResponse stepResponse_eq)

namespace Cslib.LinearAlgebra

/-! ### Bands -/

/-- A row of a step-response band: from time `t` to the next row's time, or from `t` on for the
last row, the response lies in `[lo, hi]`. -/
structure BandRow where
  /-- The time at which the row starts. -/
  t : ℚ
  /-- The lower bound on the row. -/
  lo : ℚ
  /-- The upper bound on the row. -/
  hi : ℚ

/-- A step-response band: its rows, the first starting at time `0`. -/
structure StepBand where
  /-- The rows, in order of time. -/
  rows : List BandRow

namespace StepBand

/-- The row in force at time `t`: the first row whose interval ends at or after `t` (at the time
shared by two rows, the earlier one), and the last row after the last row's time. -/
private noncomputable def rowOf : List BandRow → ℝ → BandRow
  | [], _ => ⟨0, 0, 0⟩
  | [r], _ => r
  | r :: s :: rest, t => if t ≤ (s.t : ℝ) then r else rowOf (s :: rest) t

/-- Each row paired with the time at which its interval ends, `none` for the last row. -/
@[expose] def spans : List BandRow → List (BandRow × Option ℚ)
  | [] => []
  | [r] => [(r, none)]
  | r :: s :: rest => (r, some s.t) :: spans (s :: rest)

/-- The lower envelope of a band, a piecewise-constant function with rational values: the lower
bound of the row in force at `t`, the first row whose interval ends at or after `t` (at the time
shared by two rows, the earlier one), and the last row after the last row's time. -/
noncomputable def lo (b : StepBand) (t : ℝ) : ℝ := (rowOf b.rows t).lo

/-- The upper envelope of a band, as `StepBand.lo`. -/
noncomputable def hi (b : StepBand) (t : ℝ) : ℝ := (rowOf b.rows t).hi

/-- Rows enclose `y`: the times increase, every row but the last bounds `y` on `[tₖ, tₖ₊₁]`,
and the last row bounds it on `[t_N, ∞)`. An empty list of rows encloses nothing. -/
private def EnclosesRows (y : ℝ → ℝ) : List BandRow → Prop
  | [] => False
  | [r] => ∀ t : ℝ, (r.t : ℝ) ≤ t → (r.lo : ℝ) ≤ y t ∧ y t ≤ r.hi
  | r :: s :: rest => (r.t : ℝ) ≤ s.t ∧
      (∀ t ∈ Icc (r.t : ℝ) s.t, (r.lo : ℝ) ≤ y t ∧ y t ≤ r.hi) ∧ EnclosesRows y (s :: rest)

/-- The band `b` encloses `y`: the first row starts at time `0`, the row times increase, every
row but the last bounds `y` on `[tₖ, tₖ₊₁]`, and the last row bounds it on `[t_N, ∞)`. A band
without rows encloses nothing. -/
def Encloses (b : StepBand) (y : ℝ → ℝ) : Prop :=
  (b.rows.head?.map BandRow.t = some 0) ∧ EnclosesRows y b.rows

/-- The check of one row for `StepBand.maxLe`: its upper bound is at most `M`. -/
@[expose] def maxLeRow (M : ℚ) (r : BandRow) : Bool := decide (r.hi ≤ M)

/-- Whether every upper bound of the band is at most `M`. -/
@[expose] def maxLe (b : StepBand) (M : ℚ) : Bool := b.rows.all (maxLeRow M)

/-- The check of one row, with the time at which its interval ends (`StepBand.spans`), for
`StepBand.settles`: the interval ends before `Ts`, or `yf - ε ≤ lo` and `hi ≤ yf + ε`. -/
@[expose] def settlesRow (yf ε Ts : ℚ) (p : BandRow × Option ℚ) : Bool :=
  p.2.any (· < Ts) || (decide (yf - ε ≤ p.1.lo) && decide (p.1.hi ≤ yf + ε))

/-- Whether the band settles within `ε` of `yf` from time `Ts ≥ 0` on: the band has a row, and
every row whose interval reaches `Ts` (`StepBand.spans`) has `yf - ε ≤ lo` and `hi ≤ yf + ε`
(`StepBand.settlesRow`). -/
@[expose] def settles (b : StepBand) (yf ε Ts : ℚ) : Bool :=
  decide (0 ≤ Ts) && !b.rows.isEmpty && (spans b.rows).all (settlesRow yf ε Ts)

private theorem map_fst_spans : ∀ rows : List BandRow, (spans rows).map Prod.fst = rows
  | [] => rfl
  | [_] => rfl
  | r :: s :: rest => by rw [spans, List.map_cons, map_fst_spans (s :: rest)]

variable {y : ℝ → ℝ}

/-- **Coverage.** From the first row's time on, the row in force at `t` (`StepBand.rowOf`) is
listed in `StepBand.spans` with an end time, if any, at or after `t`, and it bounds `y t`. -/
private theorem enclosesRows_rowOf : ∀ {rows : List BandRow} {r : BandRow},
    rows.head? = some r → EnclosesRows y rows → ∀ {t : ℝ}, (r.t : ℝ) ≤ t →
      (∃ e, (rowOf rows t, e) ∈ spans rows ∧ ∀ u ∈ e, t ≤ u) ∧
        ((rowOf rows t).lo : ℝ) ≤ y t ∧ y t ≤ (rowOf rows t).hi
  | [], _, h, _, _, _ => by simp at h
  | [r], _, h, he, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨⟨none, by simp [rowOf, spans]⟩, he t ht⟩
  | r :: s :: rest, _, h, he, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [rowOf]
    split_ifs with hts
    · exact ⟨⟨some s.t, by simp [spans], by simpa using hts⟩, he.2.1 t ⟨ht, hts⟩⟩
    · obtain ⟨⟨e, hm, hu⟩, hy⟩ := enclosesRows_rowOf rfl he.2.2 (le_of_lt (not_le.1 hts))
      exact ⟨⟨e, by rw [spans]; exact List.mem_cons_of_mem _ hm, hu⟩, hy⟩

/-- The row in force at `t ≥ 0` in a band that encloses `y`. -/
private theorem Encloses.rowOf {b : StepBand} (h : b.Encloses y) {t : ℝ} (ht : 0 ≤ t) :
    (∃ e, (rowOf b.rows t, e) ∈ spans b.rows ∧ ∀ u ∈ e, t ≤ u) ∧
      ((rowOf b.rows t).lo : ℝ) ≤ y t ∧ y t ≤ (rowOf b.rows t).hi := by
  obtain ⟨h0, he⟩ := h
  cases hb : b.rows with
  | nil => rw [hb] at he; exact he.elim
  | cons r rest =>
    rw [hb] at h0 he
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    exact enclosesRows_rowOf rfl he (by rw [h0]; exact_mod_cast ht)

/-- **A band encloses on `[0, ∞)`.** If `b` encloses `y`, then `lo b t ≤ y t ≤ hi b t` for
every `t ≥ 0`. -/
theorem Encloses.lo_le_and_le_hi {b : StepBand} (h : b.Encloses y) {t : ℝ} (ht : 0 ≤ t) :
    b.lo t ≤ y t ∧ y t ≤ b.hi t :=
  (h.rowOf ht).2

private theorem mem_of_mem_spans {rows : List BandRow} {r : BandRow} {e : Option ℚ}
    (h : (r, e) ∈ spans rows) : r ∈ rows := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  rwa [map_fst_spans] at this

private theorem enclosesRows_mem : ∀ {rows : List BandRow}, EnclosesRows y rows →
    ∀ r ∈ rows, (r.lo : ℝ) ≤ y r.t ∧ y r.t ≤ r.hi
  | [], h, _, _ => h.elim
  | [r], h, _, hr => by
    rw [List.mem_singleton] at hr
    subst hr
    exact h _ le_rfl
  | r :: s :: rest, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.2.1 _ ⟨le_rfl, h.1⟩
    · exact enclosesRows_mem h.2.2 x hx

private theorem enclosesRows_head_le :
    ∀ {rows : List BandRow} {r₀ : BandRow}, rows.head? = some r₀ →
    EnclosesRows y rows → ∀ r ∈ rows, (r₀.t : ℝ) ≤ r.t
  | [], _, h, _, _, _ => by simp at h
  | [r], _, h, _, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [List.mem_singleton] at hx
    subst h hx
    exact le_rfl
  | r :: s :: rest, _, h, he, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact he.1.trans (enclosesRows_head_le rfl he.2.2 x hx)

/-- **The enclosure at a row's time.** If `b` encloses `y`, each row's time is nonnegative and
the row bounds `y` at that time. A row with `lo ≥ M` thus proves that `y` reaches `M`, for
instance a lower bound on the overshoot. -/
theorem Encloses.mem_rows {b : StepBand} (h : b.Encloses y) :
    ∀ r ∈ b.rows, 0 ≤ (r.t : ℝ) ∧ (r.lo : ℝ) ≤ y r.t ∧ y r.t ≤ r.hi := by
  intro r hr
  refine ⟨?_, enclosesRows_mem h.2 r hr⟩
  obtain ⟨h0, he⟩ := h
  cases hb : b.rows with
  | nil => rw [hb] at hr; simp at hr
  | cons r₀ rest =>
    rw [hb] at h0 he hr
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    have := enclosesRows_head_le rfl he r hr
    rwa [h0, Rat.cast_zero] at this

/-- **A bound on the response, from the band.** If `b` encloses `y` and `b.maxLe M`, then
`y t ≤ M` for every `t ≥ 0`. With `M = (1 + θ) y∞` for the final value `y∞ > 0`, this bounds
the overshoot by `θ`. -/
theorem Encloses.le_of_maxLe {b : StepBand} (h : b.Encloses y) {M : ℚ} (hM : b.maxLe M = true)
    {t : ℝ} (ht : 0 ≤ t) : y t ≤ M := by
  obtain ⟨⟨_, hm, -⟩, -, hy⟩ := h.rowOf ht
  have hr := of_decide_eq_true (List.all_eq_true.1 hM _ (mem_of_mem_spans hm))
  exact hy.trans (by exact_mod_cast hr)

private theorem abs_sub_le_of_row {r : BandRow} {yf ε : ℚ} {x : ℝ}
    (h1 : yf - ε ≤ r.lo) (h2 : r.hi ≤ yf + ε) (hx : (r.lo : ℝ) ≤ x ∧ x ≤ r.hi) :
    |x - yf| ≤ ε := by
  rw [abs_le]
  constructor <;> cast_linarith only [h1, h2, hx.1, hx.2]

/-- **Settling, from the band.** If `b` encloses `y` and `b.settles yf ε Ts`, then
`|y t - yf| ≤ ε` for every `t ≥ Ts`. -/
theorem Encloses.abs_sub_le_of_settles {b : StepBand} (h : b.Encloses y) {yf ε Ts : ℚ}
    (hs : b.settles yf ε Ts = true) {t : ℝ} (ht : (Ts : ℝ) ≤ t) : |y t - yf| ≤ ε := by
  rw [settles, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hT : (0 : ℝ) ≤ Ts := by exact_mod_cast hs.1.1
  obtain ⟨⟨e, hm, hu⟩, hy⟩ := h.rowOf (hT.trans ht)
  have hr := hs.2 _ hm
  simp only [settlesRow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hlt | ⟨h1, h2⟩
  · cases e with
    | none => simp at hlt
    | some u =>
      simp only [Option.any_some, decide_eq_true_eq] at hlt
      exact absurd (ht.trans (hu u rfl)) (not_le.2 (by exact_mod_cast hlt))
  · exact abs_sub_le_of_row h1 h2 hy

/-- Rows that enclose `y` enclose every `y'` that agrees with `y` from the first row's time on. -/
private theorem enclosesRows_congr {y' : ℝ → ℝ} {t₀ : ℝ} (hy : ∀ t, t₀ ≤ t → y t = y' t) :
    ∀ {rows : List BandRow} {r : BandRow}, rows.head? = some r → t₀ ≤ r.t →
      EnclosesRows y rows → EnclosesRows y' rows
  | [], _, _, _, h => h.elim
  | [r], _, h, h0, he => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact fun t ht => hy t (h0.trans ht) ▸ he t ht
  | r :: s :: rest, _, h, h0, he => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨he.1, fun t ht => hy t (h0.trans ht.1) ▸ he.2.1 t ht,
      enclosesRows_congr hy rfl (h0.trans he.1) he.2.2⟩

end StepBand

/-! ### Exact vector operations -/

/-- The first `n` entries of `a • v + b • w`, for `v`, `w` padded with zeros. -/
@[expose] def vecLin (n : ℕ) (a b : ℚ) (v w : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin n => a * v.getD i 0 + b * w.getD i 0

/-- `vecLin` computes `a • v + b • w` over `ℝ`. -/
private theorem realOfList_vecLin (n : ℕ) (a b : ℚ) (v w : List ℚ) :
    realOfList n (vecLin n a b v w) = (a : ℝ) • realOfList n v + (b : ℝ) • realOfList n w := by
  funext i
  simp [realOfList, vecLin, ofList_apply, List.getD_eq_getElem?_getD]

/-- The Taylor recurrence from index `j`: with `term = (h ^ j / j!) A ^ j c` and
`sum = ∑_{i < j} (h ^ i / i!) A ^ i c`, `K` more steps give the sum up to `j + K` and the term of
index `j + K`. -/
@[expose] def taylorAux (n : ℕ) (A : List (List ℚ)) (h : ℚ) :
    ℕ → ℕ → List ℚ → List ℚ → List ℚ × List ℚ
  | _, 0, term, sum => (sum, term)
  | j, K + 1, term, sum => taylorAux n A h (j + 1) K
      (vecLin n (h / (j + 1)) 0 (rowsMulVec n n A term) []) (vecLin n 1 1 sum term)

/-- The Taylor sum `∑_{j < K} (h ^ j / j!) A ^ j c` and the first omitted term
`(h ^ K / K!) A ^ K c`, in exact rational arithmetic. -/
@[expose] def taylor (n : ℕ) (A : List (List ℚ)) (h : ℚ) (K : ℕ) (c : List ℚ) :
    List ℚ × List ℚ :=
  taylorAux n A h 0 K c []

private theorem taylorAux_spec (n : ℕ) (A : List (List ℚ)) (h : ℚ) (c₀ : Fin n → ℝ) :
    ∀ (K j : ℕ) (term sum : List ℚ),
      realOfList n term = ((h : ℝ) ^ j / j.factorial) • (realOfRows n n A ^ j *ᵥ c₀) →
      realOfList n sum = ∑ i ∈ Finset.range j,
        ((h : ℝ) ^ i / i.factorial) • (realOfRows n n A ^ i *ᵥ c₀) →
      realOfList n (taylorAux n A h j K term sum).1 = ∑ i ∈ Finset.range (j + K),
          ((h : ℝ) ^ i / i.factorial) • (realOfRows n n A ^ i *ᵥ c₀) ∧
        realOfList n (taylorAux n A h j K term sum).2 =
          ((h : ℝ) ^ (j + K) / (j + K).factorial) • (realOfRows n n A ^ (j + K) *ᵥ c₀)
  | 0, j, term, sum, ht, hs => by simpa [taylorAux] using ⟨hs, ht⟩
  | K + 1, j, term, sum, ht, hs => by
    rw [taylorAux, show j + (K + 1) = j + 1 + K by omega]
    refine taylorAux_spec n A h c₀ K (j + 1) _ _ ?_ ?_
    · rw [realOfList_vecLin, realOfList_nil, ← realOfRows_mulVec, ht, mulVec_smul,
        mulVec_mulVec, ← pow_succ', smul_zero, add_zero, smul_smul, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
      ring
    · rw [realOfList_vecLin, hs, ht, Finset.sum_range_succ]
      simp

/-- **Soundness of the Taylor computation.** -/
theorem realOfList_taylor (n : ℕ) (A : List (List ℚ)) (h : ℚ) (K : ℕ) (c : List ℚ) :
    realOfList n (taylor n A h K c).1 = ∑ j ∈ Finset.range K,
        ((h : ℝ) ^ j / j.factorial) • (realOfRows n n A ^ j *ᵥ realOfList n c) ∧
      realOfList n (taylor n A h K c).2 =
        ((h : ℝ) ^ K / K.factorial) • (realOfRows n n A ^ K *ᵥ realOfList n c) := by
  simpa [taylor] using taylorAux_spec n A h (realOfList n c) K 0 c [] (by simp)
    (by simp [realOfList_nil])

/-! ### One Taylor step in the energy norm -/

section Taylor

variable {n m p : ℕ} {G : RatLTI n m p}

/-- The energy seminorm `‖w‖_P = ‖F w‖₂`, through a factor `F` of `P` (`wᵀ P w = ‖F w‖₂²`).
Shared by the step-band, free-response and `L¹` checkers. -/
noncomputable abbrev energyNorm (F : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ w)‖

/-- The triangle inequality for the energy seminorm. -/
theorem energyNorm_add_le (F : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    energyNorm F (a + b) ≤ energyNorm F a + energyNorm F b := by
  simp only [energyNorm, mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem sq_apply_le_dotProduct_self (x : Fin p → ℝ) (i : Fin p) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

variable {P : List (List ℚ)} {K : DecayConstants} {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n P) K τ)
include hF hI

omit hI in
/-- The energy seminorm is monotone in the quadratic form: `vᵀ P v ≤ wᵀ P w` gives
`‖v‖_P ≤ ‖w‖_P`. -/
theorem energyNorm_le_of_dotProduct_le {v w : Fin n → ℝ}
    (h : v ⬝ᵥ realOfRows n n P *ᵥ v ≤ w ⬝ᵥ realOfRows n n P *ᵥ w) :
    energyNorm F v ≤ energyNorm F w := by
  rw [hF, hF] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

omit hI in
/-- A quadratic bound `g² xᵀ P x ≤ e²` with `g, e ≥ 0` gives `g ‖x‖_P ≤ e`. -/
theorem mul_energyNorm_le_of_quadForm {x : List ℚ} {g e : ℚ} (hg : 0 ≤ g) (he : 0 ≤ e)
    (h : g ^ 2 * quadForm n P x ≤ e ^ 2) : (g : ℝ) * energyNorm F (realOfList n x) ≤ e := by
  have h : ((g ^ 2 * quadForm n P x : ℚ) : ℝ) ≤ ((e ^ 2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h
  rw [cast_quadForm, hF, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by exact_mod_cast hg) (norm_nonneg _))
    (by exact_mod_cast he) two_ne_zero).1 h

/-- The flow does not increase the energy seminorm: `‖exp (t A) w‖_P ≤ ‖w‖_P` for `t ≥ 0`. -/
theorem energyNorm_exp_le (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    energyNorm F (exp (t • G.toSystem.A) *ᵥ w) ≤ energyNorm F w :=
  energyNorm_le_of_dotProduct_le hF (dotProduct_mulVec_exp_smul_le hI.posSemidef_lyap w ht)

omit hF in
private theorem out_sq_le {o : Fin p} (w : Fin n → ℝ) :
    (G.toSystem.C *ᵥ w) o ^ 2 ≤ K.γ * (w ⬝ᵥ realOfRows n n P *ᵥ w) := by
  have h1 := sq_apply_le_dotProduct_self (G.toSystem.C *ᵥ w) o
  have h2 := hI.output.dotProduct_mulVec_nonneg w
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_mulVec w G.toSystem.Cᵀ, vecMul_transpose] at h2
  linarith

/-- **The output in the energy norm.** If `P` satisfies the decay inequalities of `G` with
`‖w‖_P = ‖F w‖₂`, and `γ ≤ g²` with `g ≥ 0`, then `|(C w)_o| ≤ g ‖w‖_P`. -/
theorem abs_output_le_nrm {o : Fin p} {g : ℚ} (hγ : K.γ ≤ g ^ 2) (hg : 0 ≤ g) (w : Fin n → ℝ) :
    |(G.toSystem.C *ᵥ w) o| ≤ g * ‖WithLp.toLp 2 (F *ᵥ w)‖ := by
  have h := (out_sq_le hI (o := o) w).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hγ : (K.γ : ℝ) ≤ (g : ℝ) ^ 2)
    (hI.posSemidef.dotProduct_mulVec_nonneg w |>.trans_eq (by simp)))
  rw [hF, ← mul_pow, ← sq_abs] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h

omit hI in
/-- If `2 (xᵀ P x + yᵀ P y) ≤ δ²` and `δ ≥ 0`, the sum of the two energy seminorms is at
most `δ`. This bounds the first omitted Taylor term and the rounding error together. -/
theorem add_energyNorm_le_of_quadForm {x y : List ℚ} {δ : ℚ} (hδ : 0 ≤ δ)
    (h : 2 * (quadForm n P x + quadForm n P y) ≤ δ ^ 2) :
    ‖WithLp.toLp 2 (F *ᵥ realOfList n x)‖ + ‖WithLp.toLp 2 (F *ᵥ realOfList n y)‖ ≤ δ := by
  have hc : (2 * ((realOfList n x ⬝ᵥ realOfRows n n P *ᵥ realOfList n x) +
      (realOfList n y ⬝ᵥ realOfRows n n P *ᵥ realOfList n y)) : ℝ) ≤ (δ : ℝ) ^ 2 := by
    rw [← cast_quadForm, ← cast_quadForm]
    exact_mod_cast h
  rw [hF, hF] at hc
  refine (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hδ) two_ne_zero).1 ?_
  nlinarith [sq_nonneg (energyNorm F (realOfList n x) - energyNorm F (realOfList n y))]

/-- **One Taylor step in the energy norm.** Let `P` satisfy the decay inequalities of `G`, with
`‖w‖_P = ‖F w‖₂`, and let `‖z - c‖_P ≤ r`. For `h ≥ 0`, let `T` be the Taylor sum of order
`order` of `exp (h A) c` and `q` its first omitted term (`taylor`), both exact, and let
`2 (dᵀ P d + qᵀ P q) ≤ δ²` with `d = T - c'` and `δ ≥ 0`. Then `‖exp (h A) z - c'‖_P ≤ r + δ`:
the flow does not increase `‖·‖_P`, the remainder is at most `‖q‖_P`, and `d` is the rounding
to the new center `c'`. -/
theorem taylorStep_nrm_le (order : ℕ) {z : Fin n → ℝ} {h : ℚ} (hh : 0 ≤ h) {cq cq' : List ℚ}
    {r δ : ℚ} (hz : ‖WithLp.toLp 2 (F *ᵥ (z - realOfList n cq))‖ ≤ r) (hδ : 0 ≤ δ)
    (hchk : 2 * (quadForm n P (vecLin n 1 (-1) (taylor n G.A h order cq).1 cq') +
      quadForm n P (taylor n G.A h order cq).2) ≤ δ ^ 2) :
    ‖WithLp.toLp 2 (F *ᵥ (exp ((h : ℝ) • G.toSystem.A) *ᵥ z - realOfList n cq'))‖ ≤ r + δ := by
  change energyNorm F (z - realOfList n cq) ≤ r at hz
  change energyNorm F (exp ((h : ℝ) • G.toSystem.A) *ᵥ z - realOfList n cq') ≤ r + δ
  obtain ⟨hT, hQ⟩ := realOfList_taylor n G.A h order cq
  have hT : realOfList n (taylor n G.A h order cq).1 = ∑ j ∈ Finset.range order,
      ((h : ℝ) ^ j / j.factorial) • (G.toSystem.A ^ j *ᵥ realOfList n cq) := hT
  have hQ : realOfList n (taylor n G.A h order cq).2 =
      ((h : ℝ) ^ order / order.factorial) • (G.toSystem.A ^ order *ᵥ realOfList n cq) :=
    hQ
  set E := exp ((h : ℝ) • G.toSystem.A)
  set T := realOfList n (taylor n G.A h order cq).1
  set Q := realOfList n (taylor n G.A h order cq).2
  set d := realOfList n (vecLin n 1 (-1) (taylor n G.A h order cq).1 cq')
  have hd : d = T - realOfList n cq' := by
    simp only [d, realOfList_vecLin, Rat.cast_one, one_smul, Rat.cast_neg, neg_smul, T]
    abel
  have hsplit : exp ((h : ℝ) • G.toSystem.A) *ᵥ z - realOfList n cq' =
      E *ᵥ (z - realOfList n cq) + ((E *ᵥ realOfList n cq - T) + d) := by
    rw [hd, mulVec_sub]
    abel
  -- the Taylor remainder
  have hR : energyNorm F (E *ᵥ realOfList n cq - T) ≤ energyNorm F Q := by
    have h := dotProduct_mulVec_exp_smul_sub_sum_le hI.posSemidef
      hI.posSemidef_lyap (realOfList n cq) order (s := (h : ℝ)) (by positivity)
    rw [← hQ] at h
    rw [hT]
    exact energyNorm_le_of_dotProduct_le hF h
  have hsum : energyNorm F d + energyNorm F Q ≤ δ := add_energyNorm_le_of_quadForm hF hδ hchk
  calc energyNorm F (exp ((h : ℝ) • G.toSystem.A) *ᵥ z - realOfList n cq')
      ≤ energyNorm F (E *ᵥ (z - realOfList n cq)) + (energyNorm F (E *ᵥ realOfList n cq - T) +
          energyNorm F d) := by
        have h1 := energyNorm_add_le F (E *ᵥ (z - realOfList n cq))
          ((E *ᵥ realOfList n cq - T) + d)
        have h2 := energyNorm_add_le F (E *ᵥ realOfList n cq - T) d
        rw [hsplit]
        linarith
    _ ≤ r + δ := by
        linarith [energyNorm_exp_le hF hI (z - realOfList n cq) (t := (h : ℝ)) (by positivity)]

end Taylor

/-! ### Certificates -/

/-- A comparison of two rationals made by the step-band checker: `lhs ≤ rhs`, or `lhs < rhs` when
`strict`. -/
structure StepBandCert.Comparison where
  /-- The left side. -/
  lhs : ℚ
  /-- The right side. -/
  rhs : ℚ
  /-- Whether the comparison is strict. -/
  strict : Bool

/-- Whether a comparison holds. -/
@[expose] def StepBandCert.Comparison.holds (x : StepBandCert.Comparison) : Bool :=
  bif x.strict then decide (x.lhs < x.rhs) else decide (x.lhs ≤ x.rhs)

/-- A check of the step-band checker: a comparison, computed only when the check runs, with what
the check requires and the names of the two sides, for messages. -/
structure StepBandCert.Check where
  /-- What the check requires. -/
  what : String
  /-- The name of the left side. -/
  lhsName : String
  /-- The name of the right side. -/
  rhsName : String
  /-- The comparison, computed when the check runs. -/
  cmp : Unit → StepBandCert.Comparison

/-- Whether a check holds: its comparison, computed now, holds. -/
@[expose] def StepBandCert.Check.holds (x : StepBandCert.Check) : Bool := (x.cmp ()).holds

/-- The data of a step-response certificate at one grid time `tₖ`. -/
structure GridPoint where
  /-- The center `cₖ` of the deviation `x tₖ - x∞` of the state from its final value. -/
  c : List ℚ
  /-- A radius `rₖ` with `‖x tₖ - x∞ - cₖ‖_P ≤ rₖ`. -/
  r : ℚ
  /-- A bound `sₖ` on the slope `|y'|` of the response on `[tₖ, ∞)`. -/
  s : ℚ

/-- An untrusted certificate for a step-response band. -/
structure StepBandCert where
  /-- The decay certificate: `P`, `α`, `γ` and their witnesses. -/
  decay : DecayCert
  /-- The final state `x∞`, with `A x∞ + B v = 0`. -/
  xinf : List ℚ
  /-- A gain `g ≥ 0` with `γ ≤ g²`. -/
  g : ℚ
  /-- The Taylor order `K`. -/
  order : ℕ
  /-- The number of terms of `Real.expLower` in the slope checks. -/
  expTerms : ℕ
  /-- The data at the grid times, one per row of the band. -/
  points : List GridPoint

namespace StepBandCert

variable {n m p : ℕ} (c : StepBandCert) (G : RatLTI n m p) (v : List ℚ) (o : Fin p)

/-- The final value `C x∞` of output `o`. -/
@[expose] def yinf : ℚ := (rowsMulVec p n G.C c.xinf).getD o 0

/-- The output `(C w)_o` of a deviation `w` of the state. -/
@[expose] def outDev (w : List ℚ) : ℚ := (rowsMulVec p n G.C w).getD o 0

/-- The slope energy `γ (B v)ᵀ P (B v)`. -/
@[expose] def slopeEnergy : ℚ := c.decay.γ * quadForm n c.decay.P (rowsMulVec n m G.B v)

/-- The checks of one step from row `b` (with grid data `q`) to row `b'` (with `q'`), in the
order in which `StepBandCert.stepOk` runs them: `0 < h`, `0 ≤ δ`, the Taylor step, `0 ≤ s`, the
slope bound, and the two lower and two upper row bounds. Each comparison is computed only when
its check runs, so a failed check skips the arithmetic of the later ones. -/
@[expose] def stepChecks (b b' : BandRow) (q q' : GridPoint) : List Check :=
  let h := b'.t - b.t
  let w := fun (_ : Unit) => q.s * h / 2
  let y₁ := fun (_ : Unit) => c.yinf G o + outDev G o q.c
  let y₂ := fun (_ : Unit) => c.yinf G o + outDev G o q'.c
  [⟨"the step must have positive length", "0", "h", fun _ => ⟨0, h, true⟩⟩,
    ⟨"the radius must not decrease", "0", "r' - r", fun _ => ⟨0, q'.r - q.r, false⟩⟩,
    ⟨"the Taylor remainder and the rounding error must fit the growth of the radius",
      "2 (dᵀ P d + qᵀ P q)", "(r' - r)²", fun _ =>
        let tay := taylor n G.A h c.order q.c
        let d := vecLin n 1 (-1) tay.1 q'.c
        ⟨2 * (quadForm n c.decay.P d + quadForm n c.decay.P tay.2), (q'.r - q.r) ^ 2, false⟩⟩,
    ⟨"the slope bound must be nonnegative", "0", "s", fun _ => ⟨0, q.s, false⟩⟩,
    ⟨"the slope bound must cover the slope bound of the decay certificate",
      "γ (B v)ᵀ P (B v)", "s² expLower (2 α t)", fun _ =>
        ⟨c.slopeEnergy G v, q.s ^ 2 * Real.expLower c.expTerms (2 * c.decay.α * b.t), false⟩⟩,
    ⟨"the row's lower bound must fit the enclosure at the start of the step",
      "lo + s h / 2", "y(t) - g r", fun _ => ⟨b.lo + w (), y₁ () - c.g * q.r, false⟩⟩,
    ⟨"the row's lower bound must fit the enclosure at the end of the step",
      "lo + s h / 2", "y(t') - g r'", fun _ => ⟨b.lo + w (), y₂ () - c.g * q'.r, false⟩⟩,
    ⟨"the row's upper bound must fit the enclosure at the start of the step",
      "y(t) + g r", "hi - s h / 2", fun _ => ⟨y₁ () + c.g * q.r, b.hi - w (), false⟩⟩,
    ⟨"the row's upper bound must fit the enclosure at the end of the step",
      "y(t') + g r'", "hi - s h / 2", fun _ => ⟨y₂ () + c.g * q'.r, b.hi - w (), false⟩⟩]

/-- The check of one step from row `b` (with grid data `q`) to row `b'` (with `q'`): the checks
of `StepBandCert.stepChecks` hold, run in order until one fails. -/
@[expose] def stepOk (b b' : BandRow) (q q' : GridPoint) : Bool :=
  (c.stepChecks G v o b b' q q').all Check.holds

/-- **The specification of a step**: `StepBandCert.stepOk` holds exactly when its nine
comparisons do. The soundness proofs read a step through this statement only, so a change of the
diagnostic representation (`StepBandCert.stepChecks`) changes only its proof. -/
theorem stepOk_iff (b b' : BandRow) (q q' : GridPoint) : c.stepOk G v o b b' q q' = true ↔
    0 < b'.t - b.t ∧ 0 ≤ q'.r - q.r ∧
    2 * (quadForm n c.decay.P (vecLin n 1 (-1) (taylor n G.A (b'.t - b.t) c.order q.c).1 q'.c) +
        quadForm n c.decay.P (taylor n G.A (b'.t - b.t) c.order q.c).2) ≤ (q'.r - q.r) ^ 2 ∧
    0 ≤ q.s ∧ c.slopeEnergy G v ≤ q.s ^ 2 * Real.expLower c.expTerms (2 * c.decay.α * b.t) ∧
    b.lo + q.s * (b'.t - b.t) / 2 ≤ c.yinf G o + outDev G o q.c - c.g * q.r ∧
    b.lo + q.s * (b'.t - b.t) / 2 ≤ c.yinf G o + outDev G o q'.c - c.g * q'.r ∧
    c.yinf G o + outDev G o q.c + c.g * q.r ≤ b.hi - q.s * (b'.t - b.t) / 2 ∧
    c.yinf G o + outDev G o q'.c + c.g * q'.r ≤ b.hi - q.s * (b'.t - b.t) / 2 := by
  simp only [stepOk, stepChecks, List.all_cons, List.all_nil, Check.holds, Comparison.holds,
    Bool.cond_true, Bool.cond_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]

/-- The checks of the last row `b` (with grid data `q`), on `[t_N, ∞)`, in the order in which
`StepBandCert.tailOk` runs them, each computed only when it runs. -/
@[expose] def tailChecks (b : BandRow) (q : GridPoint) : List Check :=
  let e₁ := fun (_ : Unit) => c.yinf G o - b.lo - c.g * q.r
  let e₂ := fun (_ : Unit) => b.hi - c.yinf G o - c.g * q.r
  let Q := fun (_ : Unit) => quadForm n c.decay.P q.c
  [⟨"the lower bound must be below the final value", "0", "y∞ - lo - g r",
      fun _ => ⟨0, e₁ (), false⟩⟩,
    ⟨"the upper bound must be above the final value", "0", "hi - y∞ - g r",
      fun _ => ⟨0, e₂ (), false⟩⟩,
    ⟨"the lower bound must hold from then on", "g² cᵀ P c", "(y∞ - lo - g r)²",
      fun _ => ⟨c.g ^ 2 * Q (), e₁ () ^ 2, false⟩⟩,
    ⟨"the upper bound must hold from then on", "g² cᵀ P c", "(hi - y∞ - g r)²",
      fun _ => ⟨c.g ^ 2 * Q (), e₂ () ^ 2, false⟩⟩]

/-- The check of the last row `b` (with grid data `q`), on `[t_N, ∞)`: the checks of
`StepBandCert.tailChecks` hold, run in order until one fails. -/
@[expose] def tailOk (b : BandRow) (q : GridPoint) : Bool :=
  (c.tailChecks G o b q).all Check.holds

/-- A check of `StepBandCert.rowsOk`: the step from row `b` (with grid data `q`) to the next row
`b'` (with `q'`), the last row `b` (with `q`), or a band and a grid of different lengths. -/
inductive RowCheck where
  /-- The step from row `b` (with grid data `q`) to the next row `b'` (with `q'`). -/
  | step (b b' : BandRow) (q q' : GridPoint)
  /-- The last row `b` (with grid data `q`). -/
  | tail (b : BandRow) (q : GridPoint)
  /-- The band and the grid have different lengths, or both are empty. -/
  | mismatch

/-- The checks of `StepBandCert.rowsOk`, in order: the steps between consecutive rows and then
the last row, or `RowCheck.mismatch` where the band and the grid stop matching, also for an
empty band and grid (`rowChecks [] [] = [.mismatch]`; `StepBandCert.check` rejects that case
earlier, in `StepBandCert.headOk`). -/
@[expose] def rowChecks : List BandRow → List GridPoint → List RowCheck
  | [b], [q] => [.tail b q]
  | b :: b' :: bs, q :: q' :: qs => .step b b' q q' :: rowChecks (b' :: bs) (q' :: qs)
  | _, _ => [.mismatch]

/-- Whether a check of the rows holds: `StepBandCert.stepOk` for a step, `StepBandCert.tailOk`
for the last row, and never for `RowCheck.mismatch`. -/
@[expose] def RowCheck.holds : RowCheck → Bool
  | .step b b' q q' => c.stepOk G v o b b' q q'
  | .tail b q => c.tailOk G o b q
  | .mismatch => false

/-- The checks of consecutive rows and of the last row, run in order until one fails: the checks
of `StepBandCert.rowChecks` hold (`StepBandCert.rowsOk_eq_all`). The recursion checks a step
before it reads the later rows, so compiled code rejects a failed step without traversing the
rest of the band. -/
@[expose] def rowsOk : List BandRow → List GridPoint → Bool
  | [b], [q] => c.tailOk G o b q
  | b :: b' :: bs, q :: q' :: qs => c.stepOk G v o b b' q q' && rowsOk (b' :: bs) (q' :: qs)
  | _, _ => false

/-- **The rows are checked as the diagnostics list them**: `StepBandCert.rowsOk` holds exactly
when every check of `StepBandCert.rowChecks` holds. -/
theorem rowsOk_eq_all :
    ∀ (rows : List BandRow) (pts : List GridPoint),
      c.rowsOk G v o rows pts = (rowChecks rows pts).all (RowCheck.holds c G v o)
  | [b], [q] => by simp [rowsOk, rowChecks, RowCheck.holds]
  | b :: b' :: bs, q :: q' :: qs => by
    simp [rowsOk, rowChecks, RowCheck.holds, rowsOk_eq_all (b' :: bs) (q' :: qs)]
  | [], [] | [], [_] | [], _ :: _ :: _ | [_], [] | [_], _ :: _ :: _ | _ :: _ :: _, []
  | _ :: _ :: _, [_] => rfl

/-- The checks of the first row: time `0`, center `-x∞` and radius `r₀ ≥ 0`. -/
@[expose] def headOk (k : ℕ) : List BandRow → List GridPoint → Bool
  | b :: _, q :: _ => b.t == 0 && sumIsZero k q.c c.xinf && decide (0 ≤ q.r)
  | _, _ => false

/-- The checks of `StepBandCert.check` before the rows, in order, each with how it fails and
computed only when it runs: the decay certificate is accepted, `A x∞ + B v = 0`, `g ≥ 0`,
`γ ≤ g²`, and the first row (`StepBandCert.headOk`). -/
@[expose] def headChecks (band : StepBand) : List (String × (Unit → Bool)) :=
  [("the decay certificate is rejected for the model", fun _ => c.decay.check G),
    ("the final state is not an equilibrium (A x∞ + B v ≠ 0)",
      fun _ => sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v)),
    ("the gain is negative (g < 0)", fun _ => decide (0 ≤ c.g)),
    ("the gain does not bound the output (γ > g²)", fun _ => decide (c.decay.γ ≤ c.g ^ 2)),
    ("the first row does not have time 0, center -x∞ and a nonnegative radius",
      fun _ => c.headOk n band.rows c.points)]

/-- Whether `c` certifies the band `band` for the step response of `G` to the constant input
`v` at output `o`: the decay certificate is accepted (so `G` has no direct feedthrough),
`A x∞ + B v = 0`, `g ≥ 0` with `γ ≤ g²`, and the first row (`StepBandCert.headChecks`), the
steps and the last row (`StepBandCert.rowsOk`) are accepted, checked in this order until one
fails. -/
@[expose] def check (band : StepBand) : Bool :=
  (c.headChecks G v band).all (·.2 ()) && c.rowsOk G v o band.rows c.points

/-- `StepBandCert.check` as one conjunction of its checks. -/
theorem check_eq (band : StepBand) : c.check G v o band =
    (c.decay.check G && sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v) &&
      decide (0 ≤ c.g) && decide (c.decay.γ ≤ c.g ^ 2) && c.headOk n band.rows c.points &&
      c.rowsOk G v o band.rows c.points) := by
  simp only [check, headChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-! ### Soundness -/

private theorem eq_neg_of_sumIsZero {k : ℕ} {a b : List ℚ} (h : sumIsZero k a b = true) :
    realOfList k a = -realOfList k b := by
  funext i
  have := eq_neg_of_add_eq_zero_left (sumIsZero_iff.1 h i i.is_lt)
  simp only [realOfList, ofList_apply, Pi.neg_apply]
  exact_mod_cast this

variable {c G v o}

/-- The deviation `x t - x∞ = exp (t A) (-x∞)` of the step response's state. -/
private noncomputable abbrev zc (c : StepBandCert) (G : RatLTI n m p) (t : ℝ) : Fin n → ℝ :=
  exp (t • G.toSystem.A) *ᵥ -realOfList n c.xinf

/-- The step response `C x∞ + C (x t - x∞)` at output `o`. -/
private noncomputable abbrev Yc (c : StepBandCert) (G : RatLTI n m p) (o : Fin p) (t : ℝ) : ℝ :=
  (c.yinf G o : ℝ) + (G.toSystem.C *ᵥ zc c G t) o

private theorem zc_add (t h : ℝ) : zc c G (t + h) = exp (h • G.toSystem.A) *ᵥ zc c G t := by
  rw [zc, zc, mulVec_mulVec, add_smul, add_comm, Matrix.exp_add_of_commute _ _
    (((Commute.refl G.toSystem.A).smul_left h).smul_right t)]

section Sound2

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI

omit hF hI in
include hX in
/-- The derivative of the response, `C A z = C exp (t A) (B v)`. -/
private theorem hasDerivWithinAt_Yc {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Yc c G o) ((G.toSystem.C *ᵥ (exp (t • G.toSystem.A) *ᵥ
      (G.toSystem.B *ᵥ realOfList m v))) o) (Ici 0) t := by
  have hz := hasDerivWithinAt_exp_smul_mulVec G.toSystem.A (-realOfList n c.xinf) t ht
  set L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj o).comp (Matrix.toLin' G.toSystem.C).toContinuousLinearMap
  have hL := (L.hasFDerivAt.comp_hasDerivWithinAt t hz).const_add (c.yinf G o : ℝ)
  have hcomm : G.toSystem.A * exp (t • G.toSystem.A) = exp (t • G.toSystem.A) * G.toSystem.A :=
    ((Commute.refl _).smul_right t).exp_right.eq
  convert hL using 1
  · funext x; rfl
  change _ = (G.toSystem.C *ᵥ (G.toSystem.A *ᵥ (exp (t • G.toSystem.A) *ᵥ
    -realOfList n c.xinf))) o
  rw [mulVec_mulVec (M := G.toSystem.A), hcomm, ← mulVec_mulVec, mulVec_neg,
    eq_neg_of_add_eq_zero_left hX, neg_neg]

omit hF in
/-- The slope bound on `[t, ∞)`. -/
private theorem abs_slope_le {t s : ℝ} {tq sq : ℚ} (htq : (tq : ℝ) = t) (ht : 0 ≤ t)
    (hs : 0 ≤ sq)
    (hchk : c.slopeEnergy G v ≤ sq ^ 2 * Real.expLower c.expTerms (2 * c.decay.α * tq))
    (hst : (sq : ℝ) = s) {σ : ℝ} (hσ : t ≤ σ) :
    |(G.toSystem.C *ᵥ (exp (σ • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o| ≤ s := by
  subst htq hst
  set w := G.toSystem.B *ᵥ realOfList m v
  have hγ0 : (0 : ℝ) ≤ c.decay.γ := by exact_mod_cast hI.γ_nonneg
  have hk := G.toSystem.responseKernel_mulVec_sq_le_energy hI.decay hI.output hγ0
    (realOfList m v) (ht.trans hσ)
  rw [LTISystem.responseKernel_eq, ← mulVec_mulVec, ← mulVec_mulVec] at hk
  have hE : (c.slopeEnergy G v : ℝ) = c.decay.γ * (w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w) := by
    simp only [slopeEnergy, Rat.cast_mul, cast_quadForm, ← realOfRows_mulVec, w]
    rfl
  have hW : 0 ≤ c.decay.γ * (w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w) :=
    mul_nonneg hγ0 (hI.posSemidef.dotProduct_mulVec_nonneg w |>.trans_eq (by simp))
  have hsq := ((sq_apply_le_dotProduct_self _ o).trans hk).trans (le_of_eq_of_le (by ring)
    (mul_exp_le_of_settles hI.α_pos (by exact_mod_cast ht) (sq_nonneg sq) hchk hW hE.ge hσ))
  rw [← sq_abs, Rat.cast_pow] at hsq
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by exact_mod_cast hs) two_ne_zero).1 hsq

include hγ hg in
/-- The enclosure of the output at a grid time. -/
private theorem abs_Yc_sub_le {t : ℝ} {cq : List ℚ} {r : ℚ}
    (hz : energyNorm F (zc c G t - realOfList n cq) ≤ r) :
    |Yc c G o t - ((c.yinf G o + outDev G o cq : ℚ) : ℝ)| ≤ c.g * r := by
  have h : |(G.toSystem.C *ᵥ (zc c G t - realOfList n cq)) o| ≤
      c.g * energyNorm F (zc c G t - realOfList n cq) :=
    abs_output_le_nrm hF hI hγ hg _
  rw [Rat.cast_add, outDev, cast_getD_rowsMulVec]
  simp only [Yc, mulVec_sub, Pi.sub_apply] at h ⊢
  have : (G.toSystem.C *ᵥ zc c G t) o - (realOfRows p n G.C *ᵥ realOfList n cq) o =
      (G.toSystem.C *ᵥ zc c G t) o - (G.toSystem.C *ᵥ realOfList n cq) o := rfl
  rw [show ∀ a b e : ℝ, a + b - (a + e) = b - e from fun _ _ _ => by ring]
  exact h.trans (mul_le_mul_of_nonneg_left hz (by exact_mod_cast hg))

end Sound2

section Sound3

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI hX hγ hg

/-- One accepted step gives the row's bounds and the enclosure at the next grid time. -/
private theorem row_encl {b b' : BandRow} {q q' : GridPoint} (hb : 0 ≤ (b.t : ℝ))
    (hstep : c.stepOk G v o b b' q q' = true)
    (hz : energyNorm F (zc c G b.t - realOfList n q.c) ≤ q.r) :
    (b.t : ℝ) ≤ b'.t ∧ (∀ t ∈ Icc (b.t : ℝ) b'.t, (b.lo : ℝ) ≤ Yc c G o t ∧ Yc c G o t ≤ b.hi) ∧
      energyNorm F (zc c G b'.t - realOfList n q'.c) ≤ q'.r := by
  obtain ⟨hh, hδ, hchk, hs, hsl, hl₁, hl₂, hu₁, hu₂⟩ := (stepOk_iff c G v o b b' q q').1 hstep
  have htt : (b.t : ℝ) + ((b'.t - b.t : ℚ) : ℝ) = b'.t := by push_cast; ring
  have hz' : energyNorm F (zc c G b'.t - realOfList n q'.c) ≤ q'.r := by
    have := taylorStep_nrm_le hF hI c.order hh.le hz hδ hchk
    rw [← zc_add, htt] at this
    cast_linarith only [this]
  have hlt : (b.t : ℝ) ≤ b'.t := by exact_mod_cast (show b.t ≤ b'.t by linarith)
  refine ⟨hlt, fun t ht => ?_, hz'⟩
  have e₁ := abs_Yc_sub_le hF hI hγ hg (o := o) hz
  have e₂ := abs_Yc_sub_le hF hI hγ hg (o := o) hz'
  have hder : ∀ x ∈ Icc (b.t : ℝ) b'.t, HasDerivWithinAt (Yc c G o)
      ((G.toSystem.C *ᵥ (exp (x • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o)
      (Icc (b.t : ℝ) b'.t) x := fun x hx =>
    (hasDerivWithinAt_Yc hX (hb.trans hx.1)).mono fun y hy => hb.trans hy.1
  have hbd : ∀ x ∈ Icc (b.t : ℝ) b'.t,
      ‖(G.toSystem.C *ᵥ (exp (x • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o‖ ≤
        (q.s : ℝ) := fun x hx => by
    rw [Real.norm_eq_abs]
    exact abs_slope_le hI rfl hb hs hsl rfl hx.1
  have m₁ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    ⟨le_rfl, hlt⟩ ht
  have m₂ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ht
    ⟨hlt, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.1 : (0 : ℝ) ≤ t - b.t)] at m₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.2 : (0 : ℝ) ≤ b'.t - t)] at m₂
  rw [abs_le] at e₁ e₂ m₁ m₂
  rcases le_total (t - b.t) ((b'.t - b.t) / 2) with hc | hc
  · have : (q.s : ℝ) * (t - b.t) ≤ q.s * (b'.t - b.t) / 2 := by cast_nlinarith only [hs, hc]
    constructor <;> cast_linarith only [hl₁, hu₁, e₁.1, e₁.2, m₁.1, m₁.2, this]
  · have : (q.s : ℝ) * (b'.t - t) ≤ q.s * (b'.t - b.t) / 2 := by cast_nlinarith only [hs, hc]
    constructor <;> cast_linarith only [hl₂, hu₂, e₂.1, e₂.2, m₂.1, m₂.2, this]

omit hX in
/-- An accepted last row bounds the response from its time on. -/
private theorem tail_encl {b : BandRow} {q : GridPoint}
    (htail : c.tailOk G o b q = true) (hz : energyNorm F (zc c G b.t - realOfList n q.c) ≤ q.r) :
    ∀ t : ℝ, (b.t : ℝ) ≤ t → (b.lo : ℝ) ≤ Yc c G o t ∧ Yc c G o t ≤ b.hi := by
  intro t ht
  simp only [tailOk, tailChecks, List.all_cons, List.all_nil, Check.holds, Comparison.holds,
    Bool.cond_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at htail
  obtain ⟨h₁, h₂, h₃, h₄⟩ := htail
  set C₁ := realOfList n q.c
  have hg' : (0 : ℝ) ≤ c.g := by exact_mod_cast hg
  have hgc : ∀ e : ℚ, 0 ≤ e → c.g ^ 2 * quadForm n c.decay.P q.c ≤ e ^ 2 →
      (c.g : ℝ) * energyNorm F C₁ ≤ e := fun _ he h => mul_energyNorm_le_of_quadForm hF hg he h
  have hzt : zc c G t = exp ((t - b.t) • G.toSystem.A) *ᵥ zc c G b.t := by
    rw [← zc_add]; congr 1; ring
  have hn : energyNorm F (zc c G t) ≤ q.r + energyNorm F C₁ := by
    rw [hzt]
    refine (energyNorm_exp_le hF hI _ (by linarith)).trans ?_
    calc energyNorm F (zc c G b.t) = energyNorm F ((zc c G b.t - C₁) + C₁) := by rw [sub_add_cancel]
      _ ≤ _ := (energyNorm_add_le F _ _).trans (by linarith)
  have hout := (abs_output_le_nrm hF hI (o := o) hγ hg (zc c G t)).trans
    (mul_le_mul_of_nonneg_left hn hg')
  have e₁ := hgc _ h₁ h₃
  have e₂ := hgc _ h₂ h₄
  rw [abs_le] at hout
  simp only [Yc]
  constructor <;> cast_nlinarith only [e₁, e₂, hout.1, hout.2]

/-- The induction along the rows. -/
private theorem rows_encl : ∀ {rows : List BandRow} {pts : List GridPoint} {b : BandRow}
    {q : GridPoint}, rows.head? = some b → pts.head? = some q → c.rowsOk G v o rows pts = true →
    0 ≤ (b.t : ℝ) → energyNorm F (zc c G b.t - realOfList n q.c) ≤ q.r →
    StepBand.EnclosesRows (Yc c G o) rows := by
  intro rows
  induction rows with
  | nil => intro _ _ _ hb; simp at hb
  | cons b₀ rest ih =>
    intro pts b q hb hq h h0 hz
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    cases pts with
    | nil => simp at hq
    | cons q₀ ps =>
      simp only [List.head?_cons, Option.some.injEq] at hq
      subst hq
      cases rest with
      | nil =>
        cases ps with
        | nil => exact tail_encl hF hI hγ hg h hz
        | cons _ _ => simp [rowsOk] at h
      | cons b' bs =>
        cases ps with
        | nil => simp [rowsOk] at h
        | cons q' qs =>
          rw [rowsOk, Bool.and_eq_true] at h
          obtain ⟨hle, hrow, hz'⟩ := row_encl hF hI hX hγ hg h0 h.1 hz
          exact ⟨hle, hrow, ih (pts := q' :: qs) rfl rfl h.2 (h0.trans hle) hz'⟩

end Sound3

/-- The real final state from an accepted check. -/
private theorem equilibrium_of_sumIsZero
    (h : sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v) = true) :
    G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0 := by
  have := eq_neg_of_sumIsZero h
  rw [← realOfRows_mulVec, ← realOfRows_mulVec] at this
  change realOfRows n n G.A *ᵥ _ + realOfRows n m G.B *ᵥ _ = 0
  rw [this, neg_add_cancel]

/-- The step response at output `o` is the curve of the proof, for `t ≥ 0`. -/
private theorem stepResponse_eq_Yc (hG : G.check = true)
    (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0) {t : ℝ}
    (ht : 0 ≤ t) : stepResponse G.toSystem (realOfList m v) t o = Yc c G o t := by
  rw [stepResponse_eq hX ht, RatLTI.toSystem_D G hG, zero_mulVec, add_zero, Yc, zc,
    mulVec_neg, mulVec_neg, yinf, cast_getD_rowsMulVec]
  simp only [Pi.sub_apply, Pi.neg_apply]
  rfl

/-- **Soundness of the step-band checker.** If the kernel accepts `c` for the band `band`, the
model `G`, the step input `v` and the output `o`, then `band` encloses the step response
`t ↦ (Cslib.ForMathlib.LTISystem.stepResponse G.toSystem v t) o` of the real system of `G`: on each
row's interval, and after the last row's time. -/
theorem encloses {band : StepBand} (h : c.check G v o band = true) :
    band.Encloses fun t => stepResponse G.toSystem (realOfList m v) t o := by
  simp only [check_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hX⟩, hg⟩, hγ⟩, hhead⟩, hrows⟩ := h
  have hI := DecayCert.decayInequalities hd
  have hG := DecayCert.check_model_of_check hd
  have hX := equilibrium_of_sumIsZero hX
  obtain ⟨F, hF⟩ := exists_dotProduct_mulVec_eq_norm_sq hI.posSemidef
  cases hb : band.rows with
  | nil => rw [hb] at hhead; simp [headOk] at hhead
  | cons b rest =>
    cases hp : c.points with
    | nil => rw [hb, hp] at hhead; simp [headOk] at hhead
    | cons q ps =>
      rw [hb, hp] at hhead hrows
      simp only [headOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhead
      obtain ⟨⟨hb0, hc⟩, hr⟩ := hhead
      have hc := eq_neg_of_sumIsZero hc
      have h0 : energyNorm F (zc c G b.t - realOfList n q.c) ≤ q.r := by
        simp [zc, hb0, hc, energyNorm, hr]
      refine ⟨by simp [hb, hb0], ?_⟩
      rw [hb]
      refine StepBand.enclosesRows_congr (t₀ := 0) (fun t ht => ?_) rfl (by simp [hb0])
        (rows_encl hF hI hX hγ hg rfl rfl hrows (by simp [hb0]) h0)
      exact (stepResponse_eq_Yc hG hX ht).symm

/-- **The certified final value.** If the kernel accepts `c`, the step response at output `o`
tends to the rational final value `c.yinf G o = (C x∞)_o`. -/
theorem tendsto_stepResponse {band : StepBand} (h : c.check G v o band = true) :
    Tendsto (fun t => stepResponse G.toSystem (realOfList m v) t o) atTop
      (𝓝 (c.yinf G o : ℝ)) := by
  simp only [check_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hX⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hG := DecayCert.check_model_of_check hd
  have hX := equilibrium_of_sumIsZero hX
  have := ((continuous_apply o).tendsto _).comp (Cslib.ForMathlib.LTISystem.tendsto_stepResponse
    (DecayCert.decayInequalities hd).isExponentiallyStable hX)
  rw [RatLTI.toSystem_D G hG, zero_mulVec, add_zero] at this
  rw [yinf, cast_getD_rowsMulVec]
  exact this

end StepBandCert

/-! ### Integer arithmetic over shared denominators

The rational step check normalizes every intermediate rational of the Taylor sum. Over shared
denominators the kernel does integer multiply-adds instead: with `A = Â / a`, `h = ĥ / d` and
`c = ĉ / D` (`Â`, `ĥ`, `ĉ` integer), the integer vectors `uⱼ = ĥ ʲ Âʲ ĉ` and
`σⱼ₊₁ = (j + 1) e (σⱼ + uⱼ)`, `σ₀ = 0`, with `e = a d`, give the Taylor sum and its first
omitted term over the common denominator `M = K! eᴷ D` (`taylorZ`, `taylorZ_spec`). With
`P = P̂ / p`, the check `2 (dᵀ P d + qᵀ P q) ≤ δ²` becomes one comparison of integer quadratic
forms (`tayOkZ`, `tayOkZ_sound`). The row computations are those of `RowMatrix.lean` at `ℤ`:
`rowsMulVec`, `quadForm`, `zLin`, and the scalings `ratOfZ`, `ratRowsOfZ`. -/

/-- The integer Taylor sum and first omitted term, with optional observations of the terms. -/
structure TaylorOut where
  /-- The integer Taylor sum. -/
  sum : List ℤ
  /-- The integer first omitted term. -/
  term : List ℤ
  /-- The observations of the included terms, in order, or empty when no observer is supplied. -/
  outs : List ℤ

/-- The integer Taylor recurrence from index `j`: `K` more steps of `u ↦ ĥ (Â u)` and
`σ ↦ (j + 1) e (σ + u)`. When supplied, `observe` records one integer for each included term. -/
@[expose] def taylorZAux (n : ℕ) (A : List (List ℤ)) (e hn : ℤ)
    (observe : Option (List ℤ → ℤ)) : ℕ → ℕ → List ℤ → List ℤ → TaylorOut
  | _, 0, u, σ => ⟨σ, u, []⟩
  | j, K + 1, u, σ =>
    let nextTerm := (rowsMulVec n n A u).map (hn * ·)
    let nextSum := zLin ((j + 1) * e) ((j + 1) * e) σ u
    match observe with
    | none => taylorZAux n A e hn none (j + 1) K nextTerm nextSum
    | some output =>
      let r := taylorZAux n A e hn (some output) (j + 1) K nextTerm nextSum
      { r with outs := output u :: r.outs }

/-- Observing the included terms preserves the sum and the first omitted term. -/
theorem taylorZAux_sum_term (n : ℕ) (A : List (List ℤ)) (e hn : ℤ) (output : List ℤ → ℤ) :
    ∀ (K j : ℕ) (u σ : List ℤ),
      (taylorZAux n A e hn (some output) j K u σ).sum = (taylorZAux n A e hn none j K u σ).sum ∧
      (taylorZAux n A e hn (some output) j K u σ).term = (taylorZAux n A e hn none j K u σ).term
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | K + 1, j, _, _ => taylorZAux_sum_term n A e hn output K (j + 1) _ _

/-- The integer Taylor sum and first omitted term of order `K` at the integer center `c`, both
over the common denominator `K! eᴷ D` when `c` is over `D` (`taylorZ_spec`). -/
@[expose] def taylorZ (n : ℕ) (A : List (List ℤ)) (e hn : ℤ) (K : ℕ) (c : List ℤ) :
    List ℤ × List ℤ :=
  let r := taylorZAux n A e hn none 0 K c []
  (r.sum, r.term)

/-- **The integer Taylor recurrence.** If `ĥ Z = h E A` on real vectors (`Z` the integer
matrix, `A` the real one), the invariant `u = j! Eʲ D (hʲ / j!) Aʲ c` and
`σ = j! Eʲ D ∑_{i < j} (hⁱ / i!) Aⁱ c` holds after every step. -/
private theorem taylorZAux_spec (n : ℕ) (Aq : Matrix (Fin n) (Fin n) ℝ) (A : List (List ℤ))
    (e hn : ℤ) (h D : ℝ) (c : Fin n → ℝ)
    (hZA : ∀ w : Fin n → ℝ, (hn : ℝ) • (realOfZRows n A *ᵥ w) = (h * e) • (Aq *ᵥ w)) :
    ∀ (K j : ℕ) (u σ : List ℤ),
      realOfZ n u = (j.factorial * (e : ℝ) ^ j * D) • ((h ^ j / j.factorial) • (Aq ^ j *ᵥ c)) →
      realOfZ n σ = (j.factorial * (e : ℝ) ^ j * D) •
        ∑ i ∈ Finset.range j, (h ^ i / i.factorial) • (Aq ^ i *ᵥ c) →
      realOfZ n (taylorZAux n A e hn none j K u σ).sum =
          ((j + K).factorial * (e : ℝ) ^ (j + K) * D) •
            ∑ i ∈ Finset.range (j + K), (h ^ i / i.factorial) • (Aq ^ i *ᵥ c) ∧
        realOfZ n (taylorZAux n A e hn none j K u σ).term =
          ((j + K).factorial * (e : ℝ) ^ (j + K) * D) •
            ((h ^ (j + K) / (j + K).factorial) • (Aq ^ (j + K) *ᵥ c))
  | 0, j, u, σ, hu, hs => by simpa [taylorZAux] using ⟨hs, hu⟩
  | K + 1, j, u, σ, hu, hs => by
    rw [taylorZAux, show j + (K + 1) = j + 1 + K by omega]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    refine taylorZAux_spec n Aq A e hn h D c hZA K (j + 1) _ _ ?_ ?_
    · have key : (hn : ℝ) • (realOfZRows n A *ᵥ (Aq ^ j *ᵥ c)) =
          (h * e) • (Aq ^ (j + 1) *ᵥ c) := by
        rw [hZA, mulVec_mulVec, ← pow_succ']
      rw [realOfZ_map_mul, realOfZ_rowsMulVec, hu, mulVec_smul, mulVec_smul,
        smul_comm (hn : ℝ) (_ : ℝ), smul_comm (hn : ℝ) (_ : ℝ), key]
      match_scalars
      push_cast [Nat.factorial_succ]
      field_simp
      ring
    · rw [realOfZ_zLin, hs, hu, Finset.sum_range_succ, smul_add]
      match_scalars <;> push_cast [Nat.factorial_succ] <;> field_simp <;> ring

/-- **Soundness of the integer Taylor sum.** If `ĥ Z = h e A` on real vectors and the real
center is `c₀ = D c`, then `taylorZ` gives `K! eᴷ D` times the Taylor sum of order `K` of
`exp (h A) c` and of its first omitted term. -/
theorem taylorZ_spec (n : ℕ) (Aq : Matrix (Fin n) (Fin n) ℝ) (A : List (List ℤ)) (e hn : ℤ)
    (h D : ℝ) (c : Fin n → ℝ) (cz : List ℤ) (K : ℕ)
    (hZA : ∀ w : Fin n → ℝ, (hn : ℝ) • (realOfZRows n A *ᵥ w) = (h * e) • (Aq *ᵥ w))
    (hc : realOfZ n cz = D • c) :
    realOfZ n (taylorZ n A e hn K cz).1 = (K.factorial * (e : ℝ) ^ K * D) •
        ∑ j ∈ Finset.range K, (h ^ j / j.factorial) • (Aq ^ j *ᵥ c) ∧
      realOfZ n (taylorZ n A e hn K cz).2 = (K.factorial * (e : ℝ) ^ K * D) •
        ((h ^ K / K.factorial) • (Aq ^ K *ᵥ c)) := by
  have := taylorZAux_spec n Aq A e hn h D c hZA K 0 cz [] (by simp [hc]) (by
    funext i; simp)
  simpa [taylorZ] using this

/-- **The scaled step.** For `A = Â / a` and a rational step `h = ĥ / d` (`h.num / h.den`), the
integer step `ĥ Â` is `h e A` with `e = a d`: the hypothesis of `taylorZ_spec` for these data. -/
theorem num_smul_realOfZRows_mulVec {n a : ℕ} {A : List (List ℤ)} (ha : 0 < a) (h : ℚ)
    (w : Fin n → ℝ) : (h.num : ℝ) • (realOfZRows n A *ᵥ w) =
      ((h : ℝ) * ((a * h.den : ℤ) : ℝ)) • (realOfRows n n (ratRowsOfZ a A) *ᵥ w) := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have hn : (h.num : ℝ) = (h : ℝ) * h.den := by
    have hd : (h.den : ℝ) ≠ 0 := by positivity
    rw [Rat.cast_def]
    field_simp
  rw [realOfRows_ratRowsOfZ n a A, smul_mulVec, smul_smul, hn]
  congr 1
  push_cast
  field_simp

/-- Checks the squared Taylor remainder and rounding error using a precomputed integer
Taylor sum and omitted term over `M`, and a next center `c'` over `D'`. -/
@[expose] def tayResidualOkZ (n : ℕ) (P : List (List ℤ)) (p : ℕ) (M : ℤ)
    (sum term c' : List ℤ) (D' : ℕ) (δ : ℚ) : Bool :=
  let dz := zLin D' (-M) sum c'
  decide (2 * (((quadForm n P dz : ℤ) : ℚ) + ((quadForm n P term : ℤ) : ℚ) * D' ^ 2) ≤
    δ ^ 2 * p * ((M * D' : ℤ) : ℚ) ^ 2)

/-- The integer form of the Taylor check of `StepBandCert.stepOk`, for `A = Â / a`,
`P = P̂ / p`, the step `h = ĥ / d` (`h.num / h.den`) and centers `c = ĉ / D`, `c' = ĉ' / D'`:
with `e = a d` and `M = K! eᴷ D`, the deviation `M D' (T - c') = D' σ - M ĉ'` and the omitted
term `M q = u` are integer vectors, and `2 (dᵀ P d + qᵀ P q) ≤ δ²` is checked with both sides
multiplied by `p M² D'²`. -/
@[expose] def tayOkZ (n : ℕ) (A : List (List ℤ)) (a : ℕ) (P : List (List ℤ)) (p K : ℕ) (h : ℚ)
    (c : List ℤ) (D : ℕ) (c' : List ℤ) (D' : ℕ) (δ : ℚ) : Bool :=
  let e : ℤ := a * h.den
  let tz := taylorZ n A e h.num K c
  let M : ℤ := K.factorial * e ^ K * D
  tayResidualOkZ n P p M tz.1 tz.2 c' D' δ

/-- **Soundness of the integer Taylor check**: an accepted `tayOkZ` gives the Taylor check of
`StepBandCert.stepOk` for the rational data it scales. -/
theorem tayOkZ_sound {n a p K D D' : ℕ} {A P : List (List ℤ)} {h δ : ℚ} {c c' : List ℤ}
    (ha : 0 < a) (hp : 0 < p) (hD : 0 < D) (hD' : 0 < D')
    (hchk : tayOkZ n A a P p K h c D c' D' δ = true) :
    2 * (quadForm n (ratRowsOfZ p P) (vecLin n 1 (-1)
        (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).1 (ratOfZ D' c')) +
      quadForm n (ratRowsOfZ p P) (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).2) ≤ δ ^ 2 := by
  simp only [tayOkZ, tayResidualOkZ, decide_eq_true_eq] at hchk
  set e : ℤ := a * h.den with he
  set M : ℤ := K.factorial * e ^ K * D with hM
  set tz := taylorZ n A e h.num K c
  set Aq := realOfRows n n (ratRowsOfZ a A)
  set cq := realOfList n (ratOfZ D c)
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have hD'0 : (D' : ℝ) ≠ 0 := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hZA := num_smul_realOfZRows_mulVec (n := n) (A := A) ha h
  have hc : realOfZ n c = (D : ℝ) • cq := by
    rw [show cq = _ from realOfList_ratOfZ n D c, smul_smul, mul_inv_cancel₀ hD0, one_smul]
  obtain ⟨hT, hQ⟩ := taylorZ_spec n Aq A e h.num h D cq c K hZA hc
  obtain ⟨hT', hQ'⟩ := realOfList_taylor n (ratRowsOfZ a A) h K (ratOfZ D c)
  set T := realOfList n (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).1
  set Q := realOfList n (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).2
  set Mr : ℝ := K.factorial * (e : ℝ) ^ K * D with hMr
  have hMr' : (M : ℝ) = Mr := by rw [hM, hMr]; push_cast; ring
  have hM0 : Mr ≠ 0 := by
    have : (e : ℝ) ≠ 0 := by rw [he]; push_cast; positivity
    rw [hMr]; positivity
  rw [← hT'] at hT
  rw [← hQ'] at hQ
  set d := realOfList n (vecLin n 1 (-1) (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).1
    (ratOfZ D' c'))
  have hd : d = T - ((D' : ℝ)⁻¹) • realOfZ n c' := by
    simp only [d, realOfList_vecLin, realOfList_ratOfZ, T]
    push_cast
    module
  have hdz : realOfZ n (zLin D' (-M) tz.1 c') = (Mr * D') • d := by
    rw [realOfZ_zLin, hT, hd]
    push_cast
    rw [hMr']
    match_scalars <;> field_simp
  have hPq : realOfRows n n (ratRowsOfZ p P) = ((p : ℝ)⁻¹) • realOfZRows n P :=
    realOfRows_ratRowsOfZ n p P
  have q1 := cast_quadForm_int n P (zLin D' (-M) tz.1 c')
  have q2 := cast_quadForm_int n P tz.2
  rw [hdz, mulVec_smul, dotProduct_smul, smul_dotProduct] at q1
  rw [hQ, mulVec_smul, dotProduct_smul, smul_dotProduct] at q2
  have hchk' : ((2 * (((quadForm n P (zLin D' (-M) tz.1 c') : ℤ) : ℚ) +
      ((quadForm n P tz.2 : ℤ) : ℚ) * D' ^ 2) : ℚ) : ℝ) ≤
      ((δ ^ 2 * p * ((M * D' : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hchk
  push_cast at hchk'
  rw [q1, q2, hMr'] at hchk'
  have e1 := cast_quadForm n (ratRowsOfZ p P) (vecLin n 1 (-1)
    (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).1 (ratOfZ D' c'))
  have e2 := cast_quadForm n (ratRowsOfZ p P) (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).2
  rw [hPq, smul_mulVec, dotProduct_smul] at e1 e2
  have goal : ((2 * (quadForm n (ratRowsOfZ p P) (vecLin n 1 (-1)
      (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).1 (ratOfZ D' c')) +
      quadForm n (ratRowsOfZ p P) (taylor n (ratRowsOfZ a A) h K (ratOfZ D c)).2) : ℚ) : ℝ) ≤
      ((δ ^ 2 : ℚ) : ℝ) := by
    push_cast
    rw [e1, e2]
    simp only [smul_eq_mul] at hchk' ⊢
    set X := d ⬝ᵥ realOfZRows n P *ᵥ d
    set Y := Q ⬝ᵥ realOfZRows n P *ᵥ Q
    have hpos : 0 < (p : ℝ) * (Mr * D') ^ 2 := by positivity
    have key : ((p : ℝ) * (Mr * D') ^ 2) * (2 * ((p : ℝ)⁻¹ * X + (p : ℝ)⁻¹ * Y)) ≤
        ((p : ℝ) * (Mr * D') ^ 2) * (δ : ℝ) ^ 2 := by
      have e3 : ((p : ℝ) * (Mr * D') ^ 2) * (2 * ((p : ℝ)⁻¹ * X + (p : ℝ)⁻¹ * Y)) =
          2 * (Mr * D' * (Mr * D' * X) + Mr * (Mr * Y) * D' ^ 2) := by
        field_simp
      rw [e3]
      linarith [hchk']
    exact le_of_mul_le_mul_left key hpos
  exact_mod_cast goal

namespace StepBandCert

/-- Integer data of a certificate and its model: `A = Â / a` and `P = P̂ / p`. -/
structure IntData where
  /-- The integer matrix `Â`. -/
  A : List (List ℤ)
  /-- The denominator `a` of `A`. -/
  a : ℕ
  /-- The integer matrix `P̂`. -/
  P : List (List ℤ)
  /-- The denominator `p` of `P`. -/
  p : ℕ

/-- Grid data with an integer center `ĉ` over the denominator `D`. -/
structure GridPointZ where
  /-- The integer center `ĉ`. -/
  c : List ℤ
  /-- The denominator `D` of the center. -/
  D : ℕ
  /-- The radius. -/
  r : ℚ
  /-- The slope bound. -/
  s : ℚ

/-- The rational grid data of `q`: the center `ĉ / D`. -/
@[expose] def GridPointZ.toGridPoint (q : GridPointZ) : GridPoint := ⟨ratOfZ q.D q.c, q.r, q.s⟩

variable {n m p : ℕ} (c : StepBandCert) (G : RatLTI n m p) (v : List ℚ) (o : Fin p)

/-- Whether `z` scales the state matrix of `G` and an energy matrix `P`: `a, p > 0`,
`G.A = Â / a` and `P = P̂ / p`. The step-band and `L¹` checkers share this guard. -/
@[expose] def IntData.scales (z : IntData) (P : List (List ℚ)) : Bool :=
  decide (0 < z.a) && decide (0 < z.p) && decide (G.A = ratRowsOfZ z.a z.A) &&
    decide (P = ratRowsOfZ z.p z.P)

/-- Whether `z` scales the matrices of `G` and `c`: `a, p > 0`, `G.A = Â / a`, `P = P̂ / p`. -/
@[expose] def IntData.ok (z : IntData) : Bool := z.scales G c.decay.P

/-- `StepBandCert.stepOk` with the Taylor check in integer arithmetic (`tayOkZ`). -/
@[expose] def stepOkZ (z : IntData) (b b' : BandRow) (q q' : GridPointZ) : Bool :=
  let h := b'.t - b.t
  let δ := q'.r - q.r
  let y₁ := c.yinf G o + outDev G o (ratOfZ q.D q.c)
  let y₂ := c.yinf G o + outDev G o (ratOfZ q'.D q'.c)
  let w := q.s * h / 2
  decide (0 < h) && decide (0 ≤ δ) && decide (0 < q.D) && decide (0 < q'.D) &&
    tayOkZ n z.A z.a z.P z.p c.order h q.c q.D q'.c q'.D δ &&
    decide (0 ≤ q.s) &&
    decide (c.slopeEnergy G v ≤ q.s ^ 2 * Real.expLower c.expTerms (2 * c.decay.α * b.t)) &&
    decide (b.lo + w ≤ y₁ - c.g * q.r) && decide (b.lo + w ≤ y₂ - c.g * q'.r) &&
    decide (y₁ + c.g * q.r ≤ b.hi - w) && decide (y₂ + c.g * q'.r ≤ b.hi - w)

/-- `StepBandCert.rowsOk` with integer steps (`stepOkZ`). -/
@[expose] def rowsOkZ (z : IntData) : List BandRow → List GridPointZ → Bool
  | [b], [q] => c.tailOk G o b q.toGridPoint
  | b :: b' :: bs, q :: q' :: qs => c.stepOkZ G v o z b b' q q' && rowsOkZ z (b' :: bs) (q' :: qs)
  | _, _ => false

variable {c G v o}

/-- What an accepted `IntData.scales` gives. -/
theorem IntData.scales_spec {z : IntData} {P : List (List ℚ)} (hz : z.scales G P = true) :
    0 < z.a ∧ 0 < z.p ∧ G.A = ratRowsOfZ z.a z.A ∧ P = ratRowsOfZ z.p z.P := by
  simp only [IntData.scales, Bool.and_eq_true, decide_eq_true_eq] at hz
  exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩

/-- **An accepted integer step is an accepted step.** -/
theorem stepOk_of_stepOkZ {z : IntData} (hz : z.ok c G = true) {b b' : BandRow}
    {q q' : GridPointZ} (h : c.stepOkZ G v o z b b' q q' = true) :
    c.stepOk G v o b b' q.toGridPoint q'.toGridPoint = true := by
  obtain ⟨ha, hp, hA, hP⟩ := IntData.scales_spec hz
  simp only [stepOkZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hδ⟩, hD⟩, hD'⟩, ht⟩, hs⟩, hsl⟩, hl₁⟩, hl₂⟩, hu₁⟩, hu₂⟩ := h
  rw [stepOk_iff]
  simp only [GridPointZ.toGridPoint, hA, hP]
  exact ⟨by simpa using hh, by simpa using hδ, by simpa using tayOkZ_sound ha hp hD hD' ht, hs,
    hsl, hl₁, hl₂, hu₁, hu₂⟩

/-- **Accepted integer rows are accepted rows**, for the rational grid data. -/
theorem rowsOk_of_rowsOkZ {z : IntData} (hz : z.ok c G = true) :
    ∀ (rows : List BandRow) (pts : List GridPointZ), c.rowsOkZ G v o z rows pts = true →
      c.rowsOk G v o rows (pts.map GridPointZ.toGridPoint) = true
  | [_], [_], h => h
  | _ :: _ :: _, _ :: _ :: _, h => by
    rw [rowsOkZ, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, rowsOk, stepOk_of_stepOkZ hz h.1, Bool.true_and]
    exact rowsOk_of_rowsOkZ hz _ _ h.2
  | [], _, h | [_], [], h | [_], _ :: _ :: _, h | _ :: _ :: _, [], h
  | _ :: _ :: _, [_], h => by simp [rowsOkZ] at h

end StepBandCert

end Cslib.LinearAlgebra
