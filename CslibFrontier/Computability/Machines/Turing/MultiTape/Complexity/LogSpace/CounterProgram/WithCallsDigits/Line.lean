/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Elementary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Operands of lines as digit procedures

Two shapes of value operands of the estimator's lines, as digit procedures of counter programs
with calls (`Turing.CounterProgram.WithCalls`):

* `unitVarBody`: a single digit `1` at a place read from a global register, or the zero stream if
  a flag in another global register is `0`. This is the bin of an exact line, whose place is
  `c` or `c - 3` according to the base entry.
* `scaleBody`: a normalized operand times a constant `p / q` read from global registers, then
  averaged with zero and shifted and clipped by a fixed `v`: the digits of
  `NumExpr.add v 1 (NumExpr.mul (NumExpr.const p q) e) (NumExpr.const 0 1)`
  (`digits_scale_val`). With the product of two rows as `e`, this is the product of a product
  line.
* `baseTestBody`: the test of a base entry of an exact line, on a count answered by a value
  procedure (`Turing.CounterProgram.WithCalls.Digits.ValProc`) and an exponent in a global
  register.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.unitVarBody_digitProc`: the single-digit stream.
* `Turing.CounterProgram.WithCalls.Digits.scaleBody_digitProc`: the scaled operand, with budget
  `b + (v + 26) * D + 2182` at the places `J'` with `J' + v + 26 ≤ J`.
* `Turing.CounterProgram.WithCalls.Digits.digits_scale_val`: the digits of the expression are
  those answered by `scaleBody`.
* `Turing.CounterProgram.WithCalls.Digits.scaleX_of_eq_zero`: the scaled zero stream is zero.
* `Turing.CounterProgram.WithCalls.Digits.baseTestBody_testProc`: the test of a base entry.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### A single digit at a place read from a global register -/

/-- The digit `1` at the place in global register `pr` and `0` elsewhere, or the zero digit if
global register `fr` holds `0`. It calls no procedure. -/
@[expose] def unitVarBody (pl fr pr : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.load 1 fr) <|
  .ite (.reg 1) (.const 1) (.assign 0 (.const 6)) <|
  .seq (.load 1 pr) <|
  .ite (.reg 0) (.reg 1) (.assign 0 (.const 6)) <|
  .ite (.reg 1) (.reg 0) (.assign 0 (.const 6)) (.assign 0 (.const 7))

/-- The stream of `unitVarBody`: `1` at the place `g[pr]` if `g[fr] ≠ 0`, and `0` elsewhere. -/
@[expose] def unitVarX (fr pr : ℕ) (g : List ℕ) (t : ℕ) : ℤ :=
  if g.getD fr 0 ≠ 0 ∧ t = g.getD pr 0 then 1 else 0

/-- **A single digit at a place read from a global register** answers `unitVarX` within any
budget, if two local registers with values up to `V` fit, for a bound `V` of the places, of the
flag and of the place register. -/
theorem unitVarBody_digitProc {c pl fr pr J D b V : ℕ} {Ok : List ℕ → Prop}
    (hc : P.body c = unitVarBody pl fr pr) (hpl : pl ≠ fr ∧ pl ≠ pr)
    (hV : ∀ g, Ok g → g.getD fr 0 ≤ V ∧ g.getD pr 0 ≤ V) (hJ : J ≤ V) (h7 : 7 ≤ V)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 2 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl c Ok (unitVarX fr pr) J D b := by
  intro g hg t ht _ rfl
  rw [hc]
  obtain ⟨hfV, hpV⟩ := hV g hg
  set f := g.getD fr 0 with hfdef
  set p := g.getD pr 0 with hpdef
  have hf₀ : (write g pl t).getD fr 0 = f := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h hpl.1.symm]
  have hp₀ : (write g pl t).getD pr 0 = p := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h hpl.2.symm]
  have hF : ∀ r : List ℕ, r.length ≤ 2 → (∀ v ∈ r, v ≤ V) → Fits W G (write g pl t, r) :=
    fun r hl hr => ⟨hG g hg t ht, width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans hWV)⟩
  have r₁ : P.Runs w W G (.load 0 pl) (write g pl t, []) (D * t + b) (write g pl t, [t]) :=
    runs_load_eq (hF _ (by simp) (by simp)) (hF _ (by simp) (by bound_entries))
      (by simp [write, getD_write_self])
  have r₂ : P.Runs w W G (.load 1 fr) (write g pl t, [t]) (D * t + b) (write g pl t, [t, f]) :=
    runs_load_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, hf₀])
  have h6 : ∀ a, a ≤ V → P.Runs w W G (.assign 0 (.const 6)) (write g pl t, [t, a]) (D * t + b)
      (write g pl t, [6, a]) := fun a ha =>
    runs_assign_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, Expr.eval])
  rcases Nat.eq_zero_or_pos f with hf0 | hf0
  · refine ⟨_, .seq r₁ (.seq r₂ (.ite_lt (by simp [Expr.eval, hf0]) (h6 f hfV))), rfl, ?_⟩
    simp [unitVarX, ← hfdef, hf0, code]
  have r₃ : P.Runs w W G (.load 1 pr) (write g pl t, [t, f]) (D * t + b) (write g pl t, [t, p]) :=
    runs_load_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, hp₀])
  rcases lt_trichotomy t p with htp | rfl | htp
  · refine ⟨_, .seq r₁ (.seq r₂ (.ite_ge (by simp [Expr.eval]; omega) (.seq r₃
      (.ite_lt (by simpa [Expr.eval] using htp) (h6 p hpV))))), rfl, ?_⟩
    simp [unitVarX, ← hfdef, ← hpdef, htp.ne, code]
  · refine ⟨_, .seq r₁ (.seq r₂ (.ite_ge (by simp [Expr.eval]; omega) (.seq r₃
      (.ite_ge (by simp [Expr.eval]) (.ite_ge (by simp [Expr.eval])
      (runs_assign_eq (r' := [7, p]) (hF _ (by simp) (by bound_entries))
        (hF _ (by simp) (by bound_entries)) (by simp [write, Expr.eval]))))))), rfl, ?_⟩
    simp [unitVarX, ← hfdef, ← hpdef, hf0.ne', code]
  · refine ⟨_, .seq r₁ (.seq r₂ (.ite_ge (by simp [Expr.eval]; omega) (.seq r₃
      (.ite_ge (by simp [Expr.eval]; omega)
      (.ite_lt (by simpa [Expr.eval] using htp) (h6 p hpV)))))), rfl, ?_⟩
    simp [unitVarX, ← hfdef, ← hpdef, htp.ne', code]

/-! ### A scaled operand -/

/-- The numbers of the procedures of a scaled operand and of its global registers. -/
structure ScaleIdx where
  /-- The shift and clip of the average. -/
  self : ℕ
  /-- The average of the product and zero. -/
  avg : ℕ
  /-- The constant zero. -/
  zero : ℕ
  /-- The product of the constant and the operand. -/
  mul : ℕ
  /-- The constant. -/
  cst : ℕ
  /-- The operand. -/
  opnd : ℕ
  /-- The global register of the numerator of the constant. -/
  num : ℕ
  /-- The global register of the denominator of the constant. -/
  den : ℕ

/-- The stream of a scaled operand: the product of the constant `num / den` with `y`, averaged
with zero, shifted and clipped by `v`. -/
@[expose] def scaleX (a : ScaleIdx) (v : ℕ) (y : List ℕ → ℕ → ℤ) (g : List ℕ) : ℕ → ℤ :=
  diffDigit (shiftClipApprox v (diffDigit (pairAvgApprox
    (diffDigit (mulApprox (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g)))
    (ratStream ((0 : ℕ) / (1 : ℕ) : ℚ)))))

/-- **A scaled operand.** If the bodies at the numbers `a` are the shift and clip by `v`, the
average, the constants and the product, the operand answers a normalized stream `y`, and the
constant read from global registers is at most one, then `a.self` answers `scaleX a v y` at the
places up to `J'`, with `J' + v + 26 ≤ J`, within the budget `b + (v + 26) * D + 2182`. -/
theorem scaleBody_digitProc {a : ScaleIdx} {pl v J J' D b B V : ℕ} {Ok : List ℕ → Prop}
    {y : List ℕ → ℕ → ℤ}
    (hself : P.body a.self = clipBody pl a.avg v) (havg : P.body a.avg = avgBody pl a.mul a.zero)
    (hzero : P.body a.zero = constBody pl 0 1) (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den) (hpl : pl ≠ a.num ∧ pl ≠ a.den)
    (hy : DigitProc P w W G pl a.opnd Ok y J D b) (hys : ∀ g, Ok g → IsSignedStream (y g))
    (hyv : ∀ g, Ok g → |streamVal (y g)| ≤ 1)
    (hq : ∀ g, Ok g → 0 < g.getD a.den 0 ∧ g.getD a.num 0 ≤ g.getD a.den 0 ∧
      g.getD a.den 0 ≤ V)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ : J' + v + 26 ≤ J) :
    DigitProc P w W G pl a.self Ok (scaleX a v y) J' D (b + (v + 26) * D + 2182) := by
  have hM := add_1024_le_two_pow hB
  have hWM : 12 * (2 * B + 1) ≤ W := by omega
  have hWJ : 3 * (2 * (encNat (max J V)).length + 1) ≤ W := by
    rcases le_total J V with h | h
    · rwa [max_eq_right h]
    · have := length_encNat_le_of_lt_two_pow (a := J) (p := B) (by omega)
      rw [max_eq_left h]
      omega
  have hc := constVarBody_digitProc (w := w) (D := D) (b := b) hcst hpl
    (fun g hg => ⟨(hq g hg).1, (hq g hg).2.1, (hq g hg).2.2.trans (le_max_right _ _)⟩)
    (le_max_left _ _) (by omega) (fun _ hg _ hj => hy.width_write_le hg hj) hWJ
  have hr : ∀ g, Ok g → |((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))| ≤ 1 := fun g hg =>
    abs_natCast_div_le_one (hq g hg).2.1
  have hrs : ∀ g, Ok g → IsSignedStream
      (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) := fun g hg =>
    ratStream_isSignedStream (hr g hg)
  have hrv : ∀ g, Ok g →
      |streamVal (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ)))| ≤ 1 := fun g hg =>
    abs_streamVal_ratStream_le (hr g hg)
  have hm := prodBody_digitProc (J' := J' + v + 10) hmul hc hy hrs hys hrv hyv hD hWB hB
    (by omega)
  have hGm : ∀ g, Ok g → ∀ j ≤ J' + v + 10, width (write g pl j) ≤ G :=
    fun _ hg _ hj => hy.width_write_le hg (by omega)
  have hMm : J' + v + 10 + 1024 ≤ 2 ^ B := by omega
  have hz := constBody_digitProc (w := w) (D := D) (b := b + 16 * D + 2000) (Ok := Ok)
    hzero one_pos zero_le_one (by omega) hGm hMm hWM
  have h01 : |((0 : ℕ) / (1 : ℕ) : ℚ)| ≤ 1 := by norm_num
  have hms : ∀ g, Ok g → IsSignedStream (diffDigit (mulApprox
      (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g))) := fun g hg =>
    isSignedStream_diffDigit_mulApprox (hrs g hg) (hys g hg) (hrv g hg) (hyv g hg)
  have hmv : ∀ g, Ok g → |streamVal (diffDigit (mulApprox
      (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g)))| ≤ 1 := fun g hg => by
    have h1 : |streamVal (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) *
        streamVal (y g)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hrv g hg) (hyv g hg) (abs_nonneg _) zero_le_one).trans (by norm_num)
    rwa [streamVal_diffDigit h1 (mulApprox_isScaledApprox (hrs g hg) (hys g hg))]
  have ha := avgBody_digitProc (J' := J' + v + 5) havg hm hz hms
    (fun _ _ => ratStream_isSignedStream h01) hmv
    (fun _ _ => by rw [streamVal_ratStream h01]; norm_num) (by omega) hMm hWM (by omega)
  have has : ∀ g, Ok g → IsSignedStream (diffDigit (pairAvgApprox
      (diffDigit (mulApprox (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g)))
      (ratStream ((0 : ℕ) / (1 : ℕ) : ℚ)))) := fun g hg =>
    isSignedStream_diffDigit_pairAvgApprox (hms g hg) (ratStream_isSignedStream h01) (hmv g hg)
      (abs_streamVal_ratStream_le h01)
  have hcl := clipBody_digitProc (J' := J') hself ha has (by omega)
    (by omega) hWM (by omega)
  refine hcl.mono ?_
  have e : (v + 5) * D + 5 * D + 16 * D = (v + 26) * D := by ring
  omega

/-- **The digits of a scaled expression** are those answered by `scaleBody`: the product digits
of the constant `p / q ≤ 1` and the normalized expression `e`, averaged with the digits of zero,
shifted and clipped by `v`. -/
theorem digits_scale_val {ι : Type*} (x : ι → ℕ → Dig) {p q : ℕ} (hpq : p ≤ q) (e : NumExpr ι)
    (he : |streamVal fun j => (e.digits x j).val| ≤ 1) (v t : ℕ) :
    ((NumExpr.add v 1 (.mul (.const p q) e) (.const 0 1)).digits x t).val =
      diffDigit (shiftClipApprox v (diffDigit (pairAvgApprox
        (diffDigit (mulApprox (ratStream ((p : ℚ) / (q : ℕ))) fun j => (e.digits x j).val))
        (ratStream ((0 : ℕ) / (1 : ℕ) : ℚ))))) t := by
  have hr : |((p : ℚ) / (q : ℕ))| ≤ 1 := abs_natCast_div_le_one hpq
  have h01 : |((0 : ℕ) / (1 : ℕ) : ℚ)| ≤ 1 := by norm_num
  have hm : (fun j => ((NumExpr.mul (.const p q) e).digits x j).val) =
      diffDigit (mulApprox (ratStream ((p : ℚ) / (q : ℕ))) fun j => (e.digits x j).val) :=
    funext (NumExpr.digits_mul_const_val x hpq e he)
  have hz : (fun j => ((NumExpr.const 0 1 : NumExpr ι).digits x j).val) =
      ratStream ((0 : ℕ) / (1 : ℕ) : ℚ) := by
    funext j
    simp only [NumExpr.digits, ofApprox]
    exact toDig_val (ratStream_isSignedStream h01 j)
  have h1 : |streamVal (ratStream ((p : ℚ) / (q : ℕ))) * streamVal fun j => (e.digits x j).val|
      ≤ 1 := by
    rw [abs_mul, streamVal_ratStream hr]
    exact (mul_le_mul (by exact_mod_cast hr) he (abs_nonneg _) zero_le_one).trans (by norm_num)
  have ha : |streamVal fun j => ((NumExpr.mul (.const p q) e).digits x j).val| ≤ 1 := by
    rwa [hm, streamVal_diffDigit h1 (mulApprox_isScaledApprox
      (ratStream_isSignedStream hr) (isSignedStream_val _))]
  have hb : |streamVal fun j => ((NumExpr.const 0 1 : NumExpr ι).digits x j).val| ≤ 1 := by
    rw [hz, streamVal_ratStream h01]
    norm_num
  rw [NumExpr.digits_add_val x v 1 ha hb t, hm, hz]
  norm_num

/-- The scaled operand of the zero stream is the zero stream. -/
theorem scaleX_of_eq_zero (a : ScaleIdx) (v : ℕ) {y : List ℕ → ℕ → ℤ} {g : List ℕ}
    (hy : y g = 0) : scaleX a v y g = 0 := by
  have hd : diffDigit (0 : ℕ → ℤ) = 0 := funext fun t => by cases t <;> simp [diffDigit]
  have hf : ∀ (r : ℕ → ℤ) t k, bandFold r 0 t k = 0 := fun r t k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [bandFold, bandSum, ih]
  have hm : ∀ r : ℕ → ℤ, mulApprox r 0 = 0 := fun r => funext fun t => by simp [mulApprox, hf]
  have hr : ratStream ((0 : ℕ) / (1 : ℕ) : ℚ) = 0 := by
    rw [ratStream, show ratApprox ((0 : ℕ) / (1 : ℕ) : ℚ) = 0 from
      funext fun t => by simp [ratApprox], hd]
  have hp : pairAvgApprox 0 0 = 0 := funext fun t => by simp [pairAvgApprox, intPrefix]
  have hs : shiftClipApprox (v : ℤ) 0 = 0 := funext fun t => by
    simp only [shiftClipApprox, intPrefix, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    split
    · rfl
    · rw [min_eq_right (by positivity), max_eq_right (by simp)]
      rfl
  simp only [scaleX, hy, hm, hd, hr, hp, hs]

/-! ### The test of a base entry -/

/-- Ask the value procedure `cnt` for a count `n`, load the exponent `k` from the global register
`fk`, and answer whether `k < 2` and `k + n = 2`: the base entries `k = 0, n = 2` and
`k = 1, n = 1` of an exact line. -/
@[expose] def baseTestBody (cnt fk : ℕ) : Stmt :=
  .seq (.call 0 cnt []) <| .seq (.load 1 fk) <|
  .ite (.reg 1) (.const 2)
    (.ite (.add (.reg 0) (.reg 1)) (.const 3) (.assign 0 (.sub (.add (.reg 0) (.reg 1)) (.const 1)))
      (.assign 0 (.const 0)))
    (.assign 0 (.const 0))

/-- **The test of a base entry.** If `cnt` answers the count `v`, then `baseTestBody cnt fk`
tests whether the exponent `k` in the global register `fk` and the count are a base entry,
`k < 2` and `k + v = 2`, if two local registers with values up to `V` fit. -/
theorem baseTestBody_testProc {self cnt fk pl J n V : ℕ} {Ok : List ℕ → Prop}
    {v : List ℕ → ℕ} (hb : P.body self = baseTestBody cnt fk)
    (hcnt : ValProc P w W G pl cnt Ok v J n) (hpl : pl ≠ fk)
    (hV : ∀ g, Ok g → v g ≤ V ∧ g.getD fk 0 ≤ V)
    (hWV : 2 * (2 * (encNat V).length + 1) ≤ W) :
    TestProc P w W G pl self Ok (fun g => decide (g.getD fk 0 < 2 ∧ g.getD fk 0 + v g = 2))
      J (n + 1) := by
  intro g hg t ht _ rfl
  rw [hb]
  obtain ⟨hvV, hkV⟩ := hV g hg
  set k := g.getD fk 0 with hkdef
  have hk₀ : (write g pl t).getD fk 0 = k := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h hpl.symm]
  obtain ⟨⟨g', r'⟩, hrun, hg', hv⟩ := hcnt g hg t ht _ rfl
  have hF : ∀ r : List ℕ, r.length ≤ 2 → (∀ v ∈ r, v ≤ V) → Fits W G (write g pl t, r) :=
    fun r hl hr => ⟨hrun.fits_start.1, width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans hWV)⟩
  dsimp only at hg' hv
  subst hg'
  have r₁ : P.Runs w W G (.call 0 cnt []) (write g pl t, []) (n + 1) (write g pl t, [v g]) := by
    have := Runs.call (P := P) (w := w) (i := 0) (p := cnt) (args := []) (r := []) (n := n + 1)
      (hF _ (by simp) (by simp)) hrun
      (by rw [hv]; exact hF _ (by simp [write]) (by simp [write, hvV]))
      (by simp [width]; omega)
    simpa [write, hv] using this
  have r₂ : P.Runs w W G (.load 1 fk) (write g pl t, [v g]) (n + 1) (write g pl t, [v g, k]) :=
    runs_load_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, hk₀])
  have hz : ∀ a, a ≤ V → P.Runs w W G (.assign 0 (.const a)) (write g pl t, [v g, k]) (n + 1)
      (write g pl t, [a, k]) := fun a ha =>
    runs_assign_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, Expr.eval])
  by_cases hk : k < 2
  · by_cases hs : v g + k < 3
    · refine ⟨_, .seq r₁ (.seq r₂ (.ite_lt (by simpa [Expr.eval] using hk)
        (.ite_lt (by simpa [Expr.eval] using hs) (runs_assign_eq (r' := [v g + k - 1, k])
          (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
          (by simp [write, Expr.eval]))))), rfl, ?_⟩
      simp only [List.getD_cons_zero]
      split <;> simp_all <;> omega
    · refine ⟨_, .seq r₁ (.seq r₂ (.ite_lt (by simpa [Expr.eval] using hk)
        (.ite_ge (by simp [Expr.eval]; omega) (hz 0 (Nat.zero_le _))))), rfl, ?_⟩
      simp only [List.getD_cons_zero]
      split
      · simp_all; omega
      · simp_all
  · refine ⟨_, .seq r₁ (.seq r₂ (.ite_ge (by simp [Expr.eval]; omega) (hz 0 (Nat.zero_le _)))),
      rfl, ?_⟩
    simp only [List.getD_cons_zero]
    split
    · simp_all; omega
    · simp_all

end Turing.CounterProgram.WithCalls.Digits
