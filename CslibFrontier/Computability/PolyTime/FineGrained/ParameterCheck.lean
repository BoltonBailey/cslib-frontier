/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.FineGrained.ParameterCheck.Core
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time parameter schedule and exact feasibility checks for subexponential `#k-SAT`

In Section 4.7 (Lemma 4.8, pp. 34–35), Section 5.5 (pp. 38–39), and Section 6.4 (Proposition 6.4,
pp. 43–44) of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], a uniform
algorithm computes the discrete replacement and sparsification parameters from input sizes and
verifies the numerical hypotheses of Lemma 4.7 and Lemma 4.8 in exact integer arithmetic, falling
back to direct evaluation on the finitely many small inputs where those checks fail rather than
referencing any noncomputable threshold constant `N₀`.

Re-exporting `CslibFrontier.Computability.PolyTime.FineGrained.ParameterCheck.Core`, this module
certifies the schedule parameters of `ReplacementParams` (`numGroups`, `numNodes`, `rowBound`,
`auxDim`, `intervalStart`), the Section 5.5 parameter selectors (`heavyDegreeCutoff`,
`heavyIncidenceCutoff`, `chooseBeta`), and the exact cleared-denominator natural-number decision
procedures (`checkBinomTail`, `checkReplacementFeasible`, `checkScheduleFeasible`) directly under
plain `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.ParameterCheck.encReplacementParams`,
  `Cslib.Complexity.SubexponentialSAT.ParameterCheck.encSizeParams`,
  `Cslib.Complexity.SubexponentialSAT.ParameterCheck.encTailParams`: role names for the encodings of
  the parameter schedule, the size parameters and the binomial-tail parameters.

## Main results

* `Cslib.Complexity.SubexponentialSAT.ParameterCheck.computableInPolyTime_numGroups`,
  `computableInPolyTime_numNodes`, `computableInPolyTime_rowBound`, `computableInPolyTime_auxDim`,
  `computableInPolyTime_intervalStart`, `computableInPolyTime_scheduleAndCheck_binary`,
  `computableInPolyTime_scheduleAndCheck_unary`: plain
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the schedule and checkers.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Section 4.6 (Lemma 4.7,
  pp. 33–34), Section 4.7 (Lemma 4.8, pp. 34–35), Section 5.5 (pp. 38–39), and Section 6.4
  (Proposition 6.4, pp. 43–44).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.ParameterCheck

open Turing.MultiTapeTM

/-! ### 3. Plain Polynomial-Time Certificates (`ComputableInPolyTime`) -/

section PolyTime

open ComputableInPolyTime

attribute [local fun_prop] binary_mul' binary_le'

/-- The parameter schedule `(λ, ν, r, Q, R, A₀)` computed by `computeScheduleParams`, all in binary:
the framed `λ`, `ν`, `r`, `Q` and `R` in turn, then `A₀`. -/
abbrev encReplacementParams : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat))))

/-- The size parameters `(((n, M), b), wmax)` of `checkReplacementFeasible` and
`checkScheduleFeasible`, all in binary and nested to the left: `wmax` follows the framed
`((n, M), b)`, `b` follows the framed `(n, M)`, and `M` follows the framed `n`. -/
abbrev encSizeParams : ((ℕ × ℕ) × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd (encProd encNat encNat) encNat) encNat

/-- The binomial-tail parameters `(((Q, r), A₀), R)` of `binomTailNumerator`, with `Q` in unary and
`r`, `A₀` and `R` in binary, nested to the left: `R` follows the framed `((Q, r), A₀)`, `A₀`
follows the framed `(Q, r)`, and `r` follows the framed unary `Q`. -/
abbrev encTailParams : ((ℕ × ℕ) × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd (encProd encUnary encNat) encNat) encNat

/-! #### Internal plain building blocks -/

/-- `ReplacementParams.numGroups` (`r`) is polynomial-time over binary naturals. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_numGroups :
    ComputableInPolyTime ReplacementParams.numGroups encNat encNat := by
  polytime [ReplacementParams.numGroups]

/-- `ReplacementParams.numGroups` (`r`) is polynomial-time from binary naturals to unary. -/
theorem computableInPolyTime_numGroups_unary :
    ComputableInPolyTime ReplacementParams.numGroups encNat encUnary := by
  refine (binary_min_unary' binary_size computableInPolyTime_numGroups).of_enc_eq fun n =>
    congrArg encUnary ?_
  exact (Nat.min_eq_right
    (((Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)).trans
      (Cslib.ForMathlib.Nat.clog_two_le_size n))).symm

/-- `ReplacementParams.numNodes` (`Q`) is polynomial-time over binary naturals. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_numNodes :
    ComputableInPolyTime ReplacementParams.numNodes encNat encNat := by
  polytime [ReplacementParams.numNodes]

/-- `ReplacementParams.numNodes` (`Q`) is polynomial-time from binary naturals to unary. -/
theorem computableInPolyTime_numNodes_unary :
    ComputableInPolyTime ReplacementParams.numNodes encNat encUnary := by
  refine (binary_min_unary' binary_size computableInPolyTime_numNodes).of_enc_eq fun n =>
    congrArg encUnary ?_
  exact (Nat.min_eq_right
    ((Nat.div_le_self _ _).trans (Cslib.ForMathlib.Nat.clog_two_le_size n))).symm

/-- `ReplacementParams.rowBound` (`R`) is polynomial-time over binary pairs `(β, n)`. -/
@[fun_prop]
theorem computableInPolyTime_rowBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => ReplacementParams.rowBound p.1 p.2)
      (encProd encNat encNat) encNat := by
  polytime [ReplacementParams.rowBound]

/-- `ReplacementParams.rowBound` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_rowBound_apply {α : Type} {encIn : α ↪ List Bool} {fβ fn : α → ℕ}
    (hβ : ComputableInPolyTime fβ encIn encNat) (hn : ComputableInPolyTime fn encIn encNat) :
    ComputableInPolyTime (fun x => ReplacementParams.rowBound (fβ x) (fn x)) encIn encNat :=
  (computableInPolyTime_rowBound.comp (hβ.prod hn)).of_enc_eq fun _ => rfl

/-- `ReplacementParams.auxDim` (`D = r ^ (2 Q) ≤ 2 ^ (λ / 128)`) is polynomial-time over binary
naturals (`encNat` to `encNat`). -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_auxDim :
    ComputableInPolyTime ReplacementParams.auxDim encNat encNat := by
  have := computableInPolyTime_numNodes_unary
  polytime [ReplacementParams.auxDim]

/-- `ReplacementParams.intervalStart` (`A₀`) is polynomial-time over binary pairs `(β, n)`. -/
@[fun_prop]
theorem computableInPolyTime_intervalStart :
    ComputableInPolyTime (fun p : ℕ × ℕ => ReplacementParams.intervalStart p.1 p.2)
      (encProd encNat encNat) encNat := by
  polytime [ReplacementParams.intervalStart]

/-- `ReplacementParams.intervalStart` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_intervalStart_apply {α : Type} {encIn : α ↪ List Bool} {fβ fn : α → ℕ}
    (hβ : ComputableInPolyTime fβ encIn encNat) (hn : ComputableInPolyTime fn encIn encNat) :
    ComputableInPolyTime (fun x => ReplacementParams.intervalStart (fβ x) (fn x)) encIn encNat :=
  (computableInPolyTime_intervalStart.comp (hβ.prod hn)).of_enc_eq fun _ => rfl

/-- `heavyDegreeCutoff` (`λ_n ^ 5`) is polynomial-time over binary naturals. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_heavyDegreeCutoff :
    ComputableInPolyTime heavyDegreeCutoff encNat encNat :=
  binary_pow' binary_clog_two_nat (const 5)

/-- `heavyIncidenceCutoff` (`b₀ = ⌈M / n⌉ ⌈√λ_n⌉`) is polynomial-time over binary pairs `(M, n)`. -/
@[fun_prop]
theorem computableInPolyTime_heavyIncidenceCutoff :
    ComputableInPolyTime (fun p : ℕ × ℕ => heavyIncidenceCutoff p.1 p.2)
      (encProd encNat encNat) encNat := by
  polytime [heavyIncidenceCutoff]

/-- `heavyIncidenceCutoff` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_heavyIncidenceCutoff_apply {α : Type} {encIn : α ↪ List Bool}
    {fM fn : α → ℕ} (hM : ComputableInPolyTime fM encIn encNat)
    (hn : ComputableInPolyTime fn encIn encNat) :
    ComputableInPolyTime (fun x => heavyIncidenceCutoff (fM x) (fn x)) encIn encNat :=
  (computableInPolyTime_heavyIncidenceCutoff.comp (hM.prod hn)).of_enc_eq fun _ => rfl

/-- `chooseBeta` is polynomial-time over binary triples `(lam, b, w)`. -/
@[fun_prop]
theorem computableInPolyTime_chooseBeta :
    ComputableInPolyTime (fun (((lam, b), w) : (ℕ × ℕ) × ℕ) => chooseBeta lam b w)
      (encProd (encProd encNat encNat) encNat) encNat := by
  have := binary_size
  have := unary_max
  exact (by polytime [chooseBeta] : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × ℕ => chooseBeta p.1.1 p.1.2 p.2)
    (encProd (encProd encNat encNat) encNat) encNat).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl

/-- `chooseBeta` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_chooseBeta_apply {α : Type} {encIn : α ↪ List Bool}
    {flam fb fw : α → ℕ} (hlam : ComputableInPolyTime flam encIn encNat)
    (hb : ComputableInPolyTime fb encIn encNat) (hw : ComputableInPolyTime fw encIn encNat) :
    ComputableInPolyTime (fun x => chooseBeta (flam x) (fb x) (fw x)) encIn encNat :=
  computableInPolyTime_chooseBeta.comp (g := fun x => ((flam x, fb x), fw x)) (by polytime)

private theorem computableInPolyTime_binomTailTerm :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => binomTailTerm p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encNat := by
  have := binary_choose
  polytime [binomTailTerm]

/-- `binomTailNumerator` is polynomial-time with `Q` in `encUnary` and `(r, A₀, R)` in `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_binomTailNumerator :
    ComputableInPolyTime
      (fun ((((Q, r), A₀), R) : ((ℕ × ℕ) × ℕ) × ℕ) => binomTailNumerator Q r A₀ R)
      encTailParams encNat := by
  have _ := computableInPolyTime_binomTailTerm
  exact (binary_sum.comp (mapWithInput (f := fun p w => binomTailTerm p.1.1.1 p.1.1.2 w)
    (by polytime [encTailParams] : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (List.range (p.1.1.1 + 1)).filter fun w =>
        !(decide (p.1.2 ≤ w) && decide (w < p.1.2 + p.2)))
      encTailParams (encList encUnary))
    (by polytime [encTailParams]))).of_enc_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- `binomTailNumerator` is also polynomial-time when both `(Q, r)` are given in `encUnary`. -/
theorem computableInPolyTime_binomTailNumerator_unary :
    ComputableInPolyTime
      (fun ((((Q, r), A₀), R) : ((ℕ × ℕ) × ℕ) × ℕ) => binomTailNumerator Q r A₀ R)
      (encProd (encProd (encProd encUnary encUnary) encNat) encNat) encNat := by
  exact computableInPolyTime_binomTailNumerator.comp
    (g := fun p : ((ℕ × ℕ) × ℕ) × ℕ => (((p.1.1.1, p.1.1.2), p.1.2), p.2))
    (by polytime [encTailParams])

/-- `binomTailNumerator` on computed inputs (`Q` unary, `(r, A₀, R)` binary). -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_binomTailNumerator_apply {α : Type}
    {encIn : α ↪ List Bool} {fQ fr fA fR : α → ℕ} (hQ : ComputableInPolyTime fQ encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encNat) (hA : ComputableInPolyTime fA encIn encNat)
    (hR : ComputableInPolyTime fR encIn encNat) :
    ComputableInPolyTime (fun x => binomTailNumerator (fQ x) (fr x) (fA x) (fR x)) encIn encNat :=
  computableInPolyTime_binomTailNumerator.comp (g := fun x => (((fQ x, fr x), fA x), fR x))
    (by polytime [encTailParams])

/-- `checkBinomTail` is polynomial-time with `Q` in `encUnary` and `(r, A₀, R, b, lam)` in
`encNat`. -/
@[fun_prop]
theorem computableInPolyTime_checkBinomTail :
    ComputableInPolyTime
      (fun ((((((Q, r), A₀), R), b), lam) : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        checkBinomTail Q r A₀ R b lam)
      (encProd (encProd encTailParams encNat) encNat) encBool := by
  refine (by polytime [checkBinomTail, encTailParams] : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        checkBinomTail p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encTailParams encNat) encNat) encBool).of_enc_eq
    fun ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ => rfl

/-- `checkBinomTail` is also polynomial-time when both `(Q, r)` are given in `encUnary`. -/
theorem computableInPolyTime_checkBinomTail_unary :
    ComputableInPolyTime
      (fun ((((((Q, r), A₀), R), b), lam) : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        checkBinomTail Q r A₀ R b lam)
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encNat) encNat) encNat)
        encNat) encBool := by
  exact computableInPolyTime_checkBinomTail.comp
    (g := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      (((((p.1.1.1.1.1, p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.1.2), p.2))
    (by polytime [encTailParams])

/-- `checkBinomTail` on computed inputs (`Q` unary, remaining parameters binary). -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_checkBinomTail_apply {α : Type} {encIn : α ↪ List Bool}
    {fQ fr fA fR fb flam : α → ℕ}
    (hQ : ComputableInPolyTime fQ encIn encUnary) (hr : ComputableInPolyTime fr encIn encNat)
    (hA : ComputableInPolyTime fA encIn encNat) (hR : ComputableInPolyTime fR encIn encNat)
    (hb : ComputableInPolyTime fb encIn encNat) (hlam : ComputableInPolyTime flam encIn encNat) :
    ComputableInPolyTime
      (fun x => checkBinomTail (fQ x) (fr x) (fA x) (fR x) (fb x) (flam x)) encIn encBool :=
  computableInPolyTime_checkBinomTail.comp
    (g := fun x => (((((fQ x, fr x), fA x), fR x), fb x), flam x)) (by polytime [encTailParams])

/-- `checkReplacementFeasible` is polynomial-time with `Q` in `encUnary` and
`(n, M, b, wmax, lam, r, A₀, R)` in `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_checkReplacementFeasible :
    ComputableInPolyTime
      (fun (((((((((n, M), b), wmax), lam), Q), r), A₀), R) :
          (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        checkReplacementFeasible n M b wmax lam Q r A₀ R)
      (encProd (encProd (encProd (encProd (encProd encSizeParams encNat) encUnary) encNat) encNat)
        encNat) encBool := by
  refine (by polytime [checkReplacementFeasible, encSizeParams] : ComputableInPolyTime
      (fun p : (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        checkReplacementFeasible p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2
          p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd (encProd encSizeParams encNat) encUnary) encNat) encNat)
        encNat) encBool).of_enc_eq
    fun ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => rfl

/-- `checkReplacementFeasible` is also polynomial-time when both `(Q, r)` are given in
`encUnary`. -/
theorem computableInPolyTime_checkReplacementFeasible_unary :
    ComputableInPolyTime
      (fun (((((((((n, M), b), wmax), lam), Q), r), A₀), R) :
          (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        checkReplacementFeasible n M b wmax lam Q r A₀ R)
      (encProd (encProd (encProd (encProd (encProd encSizeParams encNat) encUnary) encUnary) encNat)
        encNat) encBool := by
  exact computableInPolyTime_checkReplacementFeasible.comp
    (g := fun p : (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      ((((((((p.1.1.1.1.1.1.1.1, p.1.1.1.1.1.1.1.2), p.1.1.1.1.1.1.2), p.1.1.1.1.1.2),
        p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.1.2), p.2))
    (by polytime [encSizeParams])

/-- `checkReplacementFeasible` on computed inputs (`Q` unary, remaining parameters binary). -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_checkReplacementFeasible_apply {α : Type} {encIn : α ↪ List Bool}
    {fn fM fb fwmax flam fQ fr fA fR : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encNat) (hM : ComputableInPolyTime fM encIn encNat)
    (hb : ComputableInPolyTime fb encIn encNat) (hwmax : ComputableInPolyTime fwmax encIn encNat)
    (hlam : ComputableInPolyTime flam encIn encNat) (hQ : ComputableInPolyTime fQ encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encNat) (hA : ComputableInPolyTime fA encIn encNat)
    (hR : ComputableInPolyTime fR encIn encNat) :
    ComputableInPolyTime (fun x => checkReplacementFeasible (fn x) (fM x) (fb x) (fwmax x) (flam x)
      (fQ x) (fr x) (fA x) (fR x)) encIn encBool :=
  computableInPolyTime_checkReplacementFeasible.comp
    (g := fun x => ((((((((fn x, fM x), fb x), fwmax x), flam x), fQ x), fr x), fA x), fR x))
    (by polytime [encSizeParams])

/-- Computing the full Section 4.7 schedule `(λ, ν, r, Q, R, A₀)` is polynomial-time over binary
pairs `(β, n)`. -/
@[fun_prop]
theorem computableInPolyTime_computeScheduleParams :
    ComputableInPolyTime (fun p : ℕ × ℕ => computeScheduleParams p.1 p.2) (encProd encNat encNat)
      encReplacementParams := by
  polytime [computeScheduleParams, encReplacementParams]

/-- `computeScheduleParams` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_computeScheduleParams_apply {α : Type} {encIn : α ↪ List Bool}
    {fβ fn : α → ℕ} (hβ : ComputableInPolyTime fβ encIn encNat)
    (hn : ComputableInPolyTime fn encIn encNat) :
    ComputableInPolyTime (fun x => computeScheduleParams (fβ x) (fn x)) encIn
      encReplacementParams :=
  (computableInPolyTime_computeScheduleParams.comp (hβ.prod hn)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_checkScheduleFeasible_binary :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        checkScheduleFeasible p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encBool := by
  have := computableInPolyTime_numNodes_unary
  polytime [checkScheduleFeasible, computeScheduleParams]

/-- `checkScheduleFeasible` on computed binary inputs. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_checkScheduleFeasible_apply {α : Type} {encIn : α ↪ List Bool}
    {fn fM fb fwmax fβ : α → ℕ} (hn : ComputableInPolyTime fn encIn encNat)
    (hM : ComputableInPolyTime fM encIn encNat) (hb : ComputableInPolyTime fb encIn encNat)
    (hwmax : ComputableInPolyTime fwmax encIn encNat) (hβ : ComputableInPolyTime fβ encIn encNat) :
    ComputableInPolyTime
      (fun x => checkScheduleFeasible (fn x) (fM x) (fb x) (fwmax x) (fβ x)) encIn encBool :=
  computableInPolyTime_checkScheduleFeasible_binary.comp
    (g := fun x => ((((fn x, fM x), fb x), fwmax x), fβ x)) (by polytime)

/-- **Binary-`n` full-schedule and feasibility certificate (Lemma 4.8, p. 34)**: given
`(n, M, b, wmax, β)` all in binary (`encNat`), computing `(λ, ν, r, Q, R, A₀)` and deciding
`checkScheduleFeasible` runs in polynomial time in
`|encNat n| + |encNat M| + |encNat b| + |encNat wmax| + |encNat β|`. -/
theorem computableInPolyTime_scheduleAndCheck_binary :
    ComputableInPolyTime
      (fun (((((n, M), b), wmax), β) : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        (computeScheduleParams β n, checkScheduleFeasible n M b wmax β))
      (encProd encSizeParams encNat) (encProd encReplacementParams encBool) := by
  exact (computableInPolyTime_computeScheduleParams.comp
    (g := fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (p.2, p.1.1.1.1))
    (by polytime [encSizeParams])).prod computableInPolyTime_checkScheduleFeasible_binary

/-- **Composed unary-`n` full-schedule and feasibility certificate (§5.5 / Theorem 2.2)**: given
`(n_unary, M, b, wmax, β)` with `n_unary` in `encUnary` and `(M, b, wmax, β)` in `encNat`,
computing `(λ, ν, r, Q, R, A₀)` and running both `checkReplacementFeasible` and
`checkScheduleFeasible` is polynomial-time. -/
theorem computableInPolyTime_scheduleAndCheck_unary :
    ComputableInPolyTime
      (fun (((((n, M), b), wmax), β) : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        let s := computeScheduleParams β n
        let (lam, _, r, Q, R, A₀) := s
        (s,
          checkReplacementFeasible n M b wmax lam Q r A₀ R,
          checkScheduleFeasible n M b wmax β))
      (encProd (encProd (encProd (encProd encUnary encNat) encNat) encNat) encNat)
      (encProd encReplacementParams (encProd encBool encBool)) := by
  have := computableInPolyTime_numNodes_unary
  refine (by polytime [computeScheduleParams, encReplacementParams] : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        let s := computeScheduleParams p.2 p.1.1.1.1
        let (lam, _, r, Q, R, A₀) := s
        (s,
          checkReplacementFeasible p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 lam Q r A₀ R,
          checkScheduleFeasible p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2))
      (encProd (encProd (encProd (encProd encUnary encNat) encNat) encNat) encNat)
      (encProd encReplacementParams (encProd encBool encBool))).of_enc_eq
    fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl

end PolyTime

end Cslib.Complexity.SubexponentialSAT.ParameterCheck
