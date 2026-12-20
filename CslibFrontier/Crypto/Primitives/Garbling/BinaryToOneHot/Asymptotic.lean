/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CircularCorrelationRobust
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness
public import CslibFrontier.Crypto.Primitives.Garbling.LabelWord
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CodecSimulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic obliviousness for logarithmic-width binary-to-one-hot garbling

This file proves this library's own asymptotic word-level obliviousness theorems for the
binary-to-one-hot gadget `bin-to-hot` (after Heath [Heath2024], §4.1, p. 14), lifting the
per-instance concrete circular correlation robustness (CCR) reduction of
`CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness` to
`Cslib.Crypto.CircularCorrelationRobust`.

Because `bin-to-hot` hashes all `2 ^ (n + 1)` positions across `n` doubling steps, a uniform
strict PPT reduction requires a logarithmic width schedule `width : ℕ → ℕ` whose label budget
`fun k => 2 ^ width k` is polynomially bounded (with `width` computable in polynomial time in
unary, matching the `logrow` regime). In the standard model, with a single challenge, against
uniform strict PPT two-stage adversaries choosing a public index `x` of `width k + 1` bits and
distinguishing a serialized view word `oneHotViewWord`, real views are indistinguishable from the
fixed uniform word simulator `oneHotSimWord` under `CircularCorrelationRobust` (Definition 1 of
Zahur, Rosulek and Evans [ZahurRosulekEvans2015], §4.1, p. 10, in this library's form with
`(k + 2)`-bit labels, `k`-bit step tweaks `lowBits k t`, and tweak-unique uniform adversaries).

These are this library's own asymptotic gadget-obliviousness theorems. They are **not** a
formalization of [HeathKolesnikovNg2024] Theorem 3 (the full `logrow` lookup-table garbling
scheme), [Heath2024] Theorem 4 (general switch systems), or `Scheme.ObvSimSecure` of
[BellareHoangRogaway2012] (which applies to a full `Garbling.Scheme` with `∀ B ∃ S`).

The certified word reduction `oneHotReduction` checks `x.length = width k + 1 ∧ width k ≤ 2 ^ k`
and executes the canonical typed reduction `BinaryToOneHot.reduction` through
`ProbOracleComp.simulate` with `CCR.codec k` and `labelOfWord k`, feeding the serialized view word
to the adversary's guess stage; uniform strict oracle-PPT efficiency is transferred from a
word-level `OracleComp.iterate` loop over `t < width k` via stateful-oracle bisimulation. Because
`width k ≤ 2 ^ k` holds eventually when `2 ^ width k` is polynomially bounded, `oneHotReduction` is
tweak-unique at every level `k` and matches `BinaryToOneHot.reduction` at every parameter with
`width k ≤ 2 ^ k` (`oneHotObvAdvantage_eq`).

## Main definitions

* `Cslib.Crypto.Garbling.BinaryToOneHot.OneHotAdversary`: two-stage word distinguisher.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotViewWord`: serialization of `OneHotView`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.stepTweak`: `k`-bit tweak encoding step `t`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotSimWord`: uniform `(2 * n + 1) * (k + 2)`-bit view.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotRealExperiment`, `.oneHotSimExperiment`,
  `.oneHotObvAdvantage`, `.OneHotObvSecure`: asymptotic obliviousness experiments and notion.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotReduction`: uniform strict oracle-PPT CCR word
  reduction.

## Main results

* `Cslib.Crypto.Garbling.BinaryToOneHot.isPPTOn_oneHotSimWord`: uniform strict PPT simulator.
* `Cslib.Crypto.Garbling.BinaryToOneHot.isTweakUnique_oneHotReduction`: tweak uniqueness at every
  security parameter `k`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.isOraclePPT_oneHotReduction`: uniform strict oracle-PPT
  efficiency certificate for `oneHotReduction`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotObvAdvantage_eq`: exact identity equating the
  obliviousness advantage to `CCR.advantage` once `width k ≤ 2 ^ k`.
* `Cslib.Crypto.Garbling.BinaryToOneHot.CircularCorrelationRobust.negligible_oneHotObvAdvantage`,
  `.oneHotObvSecure`: asymptotic gadget obliviousness from `CircularCorrelationRobust`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
* [D. Heath, V. Kolesnikov, L. K. L. Ng, *Garbled Circuit Lookup Tables with Logarithmic Number
  of Ciphertexts*][HeathKolesnikovNg2024]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.BinaryToOneHot

open Probability Turing.MultiTapeTM

/-! ### Views, tweaks, and experiments -/

/-- A two-stage adversary choosing an input bit list `x` and distinguishing a serialized view word
(or `none` when `x` has the wrong length). -/
abbrev OneHotAdversary (σ : Type) : Type :=
  TwoStage Unit (List Bool) (Option (List Bool)) Bool σ

/-- Word serialization of a typed `OneHotView`: the `(n + 1)` input labels followed by the `n`
ciphertexts, each encoded as `k + 2` bits via `labelBits`. -/
@[expose] def oneHotViewWord {k n : ℕ}
    (view : OneHotView (BitString (k + 1) × Bool) n) : List Bool :=
  (List.ofFn fun i => labelBits (view.1 i)).flatten ++
    (List.ofFn fun i => labelBits (view.2 i)).flatten

/-- The step-indexed `k`-bit tweak `lowBits k t`, independent of position `j`. -/
@[expose] def stepTweak (k t : ℕ) (_ : Fin (t + 1) → Bool) : BitString k :=
  BitString.ofList k (BitString.lowBits k t)

/-- Different doubling steps below `2 ^ k` use different tweaks. -/
theorem stepTweak_injective {k n : ℕ} (hn : n ≤ 2 ^ k) {t t' : ℕ}
    {j : Fin (t + 1) → Bool} {j' : Fin (t' + 1) → Bool}
    (ht : t < n) (ht' : t' < n) (heq : stepTweak k t j = stepTweak k t' j') : t = t' := by
  have hbits := BitString.ofList_injOn k (BitString.length_lowBits k t)
    (BitString.length_lowBits k t') heq
  exact BitString.lowBits_injective_of_lt (ht.trans_le hn) (ht'.trans_le hn) hbits

/-- The oblivious simulator: sample `(2 * n + 1) * (k + 2)` uniform bits directly on words. -/
@[expose] noncomputable def oneHotSimWord (k n : ℕ) : ProbComp (List Bool) :=
  BitString.sampleList ((2 * n + 1) * (k + 2))

/-- The word simulator `oneHotSimWord` runs in uniform strict PPT in unary `(1^k, 1^n)`. -/
theorem isPPTOn_oneHotSimWord :
    IsPPTOn (encProd encUnary encUnary) encBits (fun (k, n) => oneHotSimWord k n) := by
  realize_ppt [oneHotSimWord]

/-- Real obliviousness experiment at parameter `k`: run `B.choose ()` to obtain `(x, st)`; if
`x.length = width k + 1`, play `BinaryToOneHot.realGame` with `CCR.atLevel hash k` and
`stepTweak k` and pass `oneHotViewWord` to `B.guess`; otherwise feed `none`. -/
@[expose] noncomputable def oneHotRealExperiment {σ : Type}
    (hash : List Bool → List Bool → List Bool) (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
    if x.length = width k + 1 then
      BinaryToOneHot.realGame (CCR.atLevel hash k) (stepTweak k) CCR.offset (width k)
        (BitString.ofList (width k + 1) x)
        (fun view => (B k).guess st (some (oneHotViewWord view)))
    else ProbComp.eval ((B k).guess st none)

/-- Ideal simulated obliviousness experiment at parameter `k`: replace the real view by a uniform
`(2 * width k + 1) * (k + 2)`-bit word from `oneHotSimWord`. -/
@[expose] noncomputable def oneHotSimExperiment {σ : Type} (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
    if x.length = width k + 1 then
      (ProbComp.eval (oneHotSimWord k (width k))).bind fun view =>
        ProbComp.eval ((B k).guess st (some view))
    else ProbComp.eval ((B k).guess st none)

/-- Advantage of `B` at parameter `k` in distinguishing real `bin-to-hot` views from uniform
simulated view words. -/
@[expose] noncomputable def oneHotObvAdvantage {σ : Type}
    (hash : List Bool → List Bool → List Bool) (width : ℕ → ℕ)
    (B : ℕ → OneHotAdversary σ) (k : ℕ) : NNReal :=
  Game.advantage (oneHotRealExperiment hash width B k) (oneHotSimExperiment width B k)

/-- Asymptotic obliviousness of the `bin-to-hot` gadget at width schedule `width`: every uniform
strict PPT two-stage adversary has negligible advantage. -/
@[expose] def OneHotObvSecure (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) : Prop :=
  ∀ (σ : Type) (encσ : σ ↪ List Bool) (B : ℕ → OneHotAdversary σ),
    TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B →
      Negligible fun k => oneHotObvAdvantage hash width B k

/-! ### Word-level reduction -/

/-- Security parameter and adversary-chosen index word for one adaptive doubling run. -/
private structure StepParams where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Adversary-chosen index word. -/
  indexBits : List Bool

/-- Frame the unary security parameter before the index word. -/
private enc_structure encStepParams : StepParams where
  secParam : encUnary,
  indexBits : encBits

/-- Fixed parameters and sampled row-matrix bits passed to each doubling step. -/
private structure StepInput where
  /-- Security parameter and chosen index word. -/
  params : StepParams
  /-- Sampled initial label-matrix bits. -/
  matrixBits : List Bool

/-- Frame the step parameters before the sampled matrix word. -/
private enc_structure encStepInput : StepInput where
  params : encStepParams,
  matrixBits : encBits

/-- Current step counter and active hot-wire index in the doubling loop. -/
private structure StepPosition where
  /-- Completed doubling-step count. -/
  step : ℕ
  /-- Binary index of the active hot wire at the current level. -/
  hot : ℕ

/-- Frame the unary step counter before the unary hot-wire index. -/
private enc_structure encStepPosition : StepPosition where
  step : encUnary,
  hot : encUnary

/-- Loop state of the word-level doubling reduction. -/
private structure StepState where
  /-- Current step counter and active hot-wire index. -/
  pos : StepPosition
  /-- Current level's evaluation labels. -/
  evalLabels : List (List Bool)
  /-- Accumulated ciphertexts from completed doubling steps. -/
  ciphertexts : List (List Bool)

/-- Frame the loop position before the right-nested evaluation-label and ciphertext lists. -/
private enc_structure encStepState : StepState where
  pos : encStepPosition,
  evalLabels : (encList encBits),
  ciphertexts : (encList encBits)

section Reduction

private def wordInit (p : StepInput) : StepState :=
  let a0 := BitString.listRow (p.params.secParam + 2) 0 p.matrixBits
  ⟨⟨0, if p.params.indexBits.getD 0 false then 1 else 0⟩, [a0, a0], []⟩

private def stepReq (p : StepInput) (st : StepState) : List Bool :=
  let k := p.params.secParam
  let t := st.pos.step
  let hot := st.pos.hot
  let evalLabels := st.evalLabels
  let zero := List.replicate (k + 2) false
  let hotLabel := (evalLabels.getD hot [] ++ zero).take (k + 2)
  hotLabel ++ (BitString.lowBits k t ++ [p.params.indexBits.getD (t + 1) false])

private def stepYsMasked (hash : List Bool → List Bool → List Bool)
    (k t hot : ℕ) (evalLabels : List (List Bool)) : List (List Bool) :=
  let zero := List.replicate (k + 2) false
  let tw := BitString.lowBits k t
  (List.range evalLabels.length).map fun idx =>
    if idx = hot then zero else (hash (evalLabels.getD idx []) tw ++ zero).take (k + 2)

private def stepYs (r : List Bool) (hot : ℕ) (evalLabels ysMasked : List (List Bool)) :
    List (List Bool) :=
  (List.range evalLabels.length).map fun idx =>
    if idx = hot then r else ysMasked.getD idx []

private def stepNextEval (k : ℕ) (evalLabels ys : List (List Bool)) : List (List Bool) :=
  (List.range evalLabels.length).flatMap fun idx =>
    [BitString.listXor (k + 2) [evalLabels.getD idx [], ys.getD idx []], ys.getD idx []]

private def stepCont (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (st : StepState) (rShort : List Bool) : StepState :=
  let k := p.params.secParam
  let zero := List.replicate (k + 2) false
  let aNew := BitString.listRow (k + 2) (st.pos.step + 1) p.matrixBits
  let r := (rShort ++ zero).take (k + 2)
  let ysMasked := stepYsMasked hash k st.pos.step st.pos.hot st.evalLabels
  let otherSum := BitString.listXor (k + 2) ysMasked
  let ct := BitString.listXor (k + 2) [aNew, r, otherSum]
  let ys := stepYs r st.pos.hot st.evalLabels ysMasked
  let nextEval := stepNextEval k st.evalLabels ys
  let nextHot := 2 * st.pos.hot + if p.params.indexBits.getD (st.pos.step + 1) false then 1 else 0
  ⟨⟨st.pos.step + 1, nextHot⟩, nextEval, st.ciphertexts ++ [ct]⟩

private def wordStep (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (st : StepState) : FunctionOracleComp Unit StepState := do
  let rShort ← List.take (p.params.secParam + 2) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), stepReq p st)
  pure (stepCont hash p st rShort)

/-- Word-level implementation of `oneHotReduction`, used to transfer the uniform strict oracle-PPT
certificate via `IsOraclePPT.congr`. -/
private noncomputable def oneHotReductionWord {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) : OracleDistinguisher :=
  fun k _ => do
    let (x, st) ← ProbOracleComp.sample ((B k).choose ())
    if x.length = width k + 1 ∧ width k ≤ 2 ^ k then do
      let A ← ProbOracleComp.sample (BitString.sampleList ((width k + 1) * (k + 2)))
      let finalState ← OracleComp.iterate (width k) (wordStep hash ⟨⟨k, x⟩, A⟩)
        (wordInit ⟨⟨k, x⟩, A⟩)
      ProbOracleComp.sample ((B k).guess st (some (A ++ finalState.ciphertexts.flatten)))
    else ProbOracleComp.sample ((B k).guess st none)

/-- **The word-level CCR reduction** for a `OneHotAdversary`: run `B.choose ()`; when the chosen
index has length `width k + 1` and `width k ≤ 2 ^ k`, run the typed `BinaryToOneHot.reduction`
against the word oracle via `CCR.codec k`, passing `oneHotViewWord` to `B.guess`; otherwise query
nothing and call `B.guess` on `none`. -/
noncomputable def oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) : OracleDistinguisher :=
  fun k _ => do
    let (x, st) ← ProbOracleComp.sample ((B k).choose ())
    if x.length = width k + 1 ∧ width k ≤ 2 ^ k then
      ProbOracleComp.simulate
        (fun q => labelOfWord k <$> ProbOracleComp.query ((CCR.codec k).encodeQuery q))
        (BinaryToOneHot.reduction (CCR.atLevel hash k) (stepTweak k) (width k)
          (BitString.ofList (width k + 1) x)
          (fun view => (B k).guess st (some (oneHotViewWord view))))
    else ProbOracleComp.sample ((B k).guess st none)

end Reduction

/-! ### Legality -/

section Legality

/-- **The word reduction is tweak-unique at every level.** On every execution at security
parameter `k`, `oneHotReduction` makes at most one query with each `k`-bit tweak: it queries only
when `width k ≤ 2 ^ k`, and then once per step `t < width k` with tweak `lowBits k t`. -/
theorem isTweakUnique_oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (oneHotReduction hash width B k [])) := by
  intro τ
  unfold oneHotReduction
  simp only [OracleCodec.adapt_bind, OracleCodec.adapt_sample]
  refine ((ProbOracleComp.isCostBounded_sample _ _).bind (m := 1) fun ⟨x, st⟩ => ?_).mono (by omega)
  dsimp only
  split_ifs with hguard
  · rw [OracleCodec.adapt_simulate_id (CCR.codec k) (fun _ => labelOfWord k)
      (fun _ => labelOfWord_labelBits)]
    exact BinaryToOneHot.isTweakUnique_reduction _ _ _
      (fun _ _ _ _ ht ht' => stepTweak_injective hguard.2 ht ht') _ _ τ
  · rw [OracleCodec.adapt_sample]
    exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)

end Legality

/-! ### Efficiency certificate -/

section Efficiency

variable {hash : List Bool → List Bool → List Bool} {width : ℕ → ℕ}
  (hh : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)
  (hw : ComputableInPolyTime width encUnary encUnary)
  (hpow : PolynomiallyBounded (fun k => 2 ^ width k))

private def StepInv (p : StepInput) (i : ℕ) (st : StepState) : Prop :=
  st.pos.step = i ∧ st.pos.hot < 2 ^ (i + 1) ∧ st.evalLabels.length = 2 ^ (i + 1) ∧
    (∀ w ∈ st.evalLabels, w.length = p.params.secParam + 2) ∧ st.ciphertexts.length = i ∧
    (∀ w ∈ st.ciphertexts, w.length = p.params.secParam + 2)

private theorem stepInv_init (p : StepInput) : StepInv p 0 (wordInit p) := by
  refine ⟨rfl, ?_, by simp [wordInit], ?_, rfl, by simp [wordInit]⟩
  · dsimp only [wordInit]
    split_ifs <;> omega
  · intro w hw
    simp only [wordInit, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp

private theorem stepInv_step (hash : List Bool → List Bool → List Bool)
    (p : StepInput) (i : ℕ) (st : StepState) (hst : StepInv p i st)
    (next : StepState) (hnext : next ∈ (wordStep hash p st).support) :
    StepInv p (i + 1) next := by
  supp_cases hnext [wordStep] with ⟨rRaw, -, hnext⟩
  rcases hnext with rfl
  rcases hst with ⟨ht, hhot, hlen, hmem, hcts, hctsMem⟩
  have hysMem : ∀ (r : List Bool) (idx : ℕ), idx < st.evalLabels.length →
      ((stepYs ((r ++ List.replicate (p.params.secParam + 2) false).take (p.params.secParam + 2))
        st.pos.hot st.evalLabels
        (stepYsMasked hash p.params.secParam st.pos.step st.pos.hot st.evalLabels)).getD
          idx []).length = p.params.secParam + 2 := by
    intro r idx hidx
    rw [stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    split_ifs with h0
    · simp [List.length_take]
    · rw [stepYsMasked, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp [h0, List.length_take]
  refine ⟨by simp [stepCont, ht], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepCont, pow_succ']
    cases p.params.indexBits.getD (st.pos.step + 1) false <;> simp <;> omega
  · simp only [stepCont, stepNextEval, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, hlen, pow_succ',
      Nat.mul_comm]
  · intro w hw
    simp only [stepCont, stepNextEval, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    obtain ⟨idx, hidx, rfl | rfl⟩ := hw
    · simp [BitString.length_listXor]
    · exact hysMem _ idx hidx
  · simp [stepCont, hcts]
  · intro w hw
    simp only [stepCont, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hctsMem w hw
    · simp [BitString.length_listXor]

private theorem length_encStepState_le (width : ℕ → ℕ) (p : StepInput) (i : ℕ)
    (hi : i ≤ width p.params.secParam) (st : StepState) (hst : StepInv p i st) :
    (encStepState st).length ≤
      4 * width p.params.secParam + 4 * 2 ^ width p.params.secParam +
        6 * (2 * 2 ^ width p.params.secParam * (2 * (p.params.secParam + 2) + 1)) + 9 := by
  rcases hst with ⟨ht, hhot, hlen, hmem, hcts, hctsMem⟩
  have h1 : st.pos.step ≤ width p.params.secParam := by omega
  have hpow2 : 2 ^ (i + 1) ≤ 2 * 2 ^ width p.params.secParam := by
    simpa [pow_succ'] using
      Nat.pow_le_pow_right two_pos (by omega : i + 1 ≤ width p.params.secParam + 1)
  have h2 : st.pos.hot ≤ 2 * 2 ^ width p.params.secParam := by omega
  have h3 : (encList encBits st.evalLabels).length ≤
      2 * 2 ^ width p.params.secParam * (2 * (p.params.secParam + 2) + 1) :=
    length_encList_le_mul encBits (by omega) fun w hw => by rw [encBits_apply, hmem w hw]
  have h4 : (encList encBits st.ciphertexts).length ≤
      2 * 2 ^ width p.params.secParam * (2 * (p.params.secParam + 2) + 1) := by
    refine length_encList_le_mul encBits ?_ fun w hw => by rw [encBits_apply, hctsMem w hw]
    have hpow1 : width p.params.secParam < 2 ^ width p.params.secParam := Nat.lt_two_pow_self
    omega
  enc_len [encStepState_apply, encStepStateFields, encStepPosition_apply, encStepPositionFields]

private theorem stepReq_polyTime :
    ComputableInPolyTime (fun pair : StepInput × StepState => stepReq pair.1 pair.2)
      (encProd encStepInput encStepState) encBits := by
  realize_ppt [stepReq]

include hh in
@[local fun_prop]
private theorem stepYsMasked_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k t hot : γ → ℕ} {evalLabels : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary)
    (hhot : ComputableInPolyTime hot encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepYsMasked hash (k x) (t x) (hot x) (evalLabels x))
      encIn (encList encBits) := by
  realize_ppt [stepYsMasked]

@[local fun_prop]
private theorem stepYs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → List Bool} {hot : γ → ℕ} {evalLabels ysMasked : γ → List (List Bool)}
    (hr : ComputableInPolyTime r encIn encBits) (hhot : ComputableInPolyTime hot encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits))
    (hysM : ComputableInPolyTime ysMasked encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepYs (r x) (hot x) (evalLabels x) (ysMasked x))
      encIn (encList encBits) := by
  realize_ppt [stepYs]

@[local fun_prop]
private theorem stepNextEval_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {evalLabels ys : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hev : ComputableInPolyTime evalLabels encIn (encList encBits))
    (hys : ComputableInPolyTime ys encIn (encList encBits)) :
    ComputableInPolyTime (fun x => stepNextEval (k x) (evalLabels x) (ys x))
      encIn (encList encBits) := by
  realize_ppt [stepNextEval]

include hh in
private theorem stepCont_polyTime :
    ComputableInPolyTime (fun q : (StepInput × StepState) × List Bool =>
      stepCont hash q.1.1 q.1.2 q.2)
      (encProd (encProd encStepInput encStepState) encBits) encStepState := by
  unfold stepCont
  polytime [BitString.listRow]

include hh hw hpow in
private theorem isOraclePPTOn_iterateWordStep :
    IsOraclePPTOn encStepInput encStepState
      (fun p => OracleComp.iterate (width p.params.secParam) (wordStep hash p) (wordInit p)) := by
  have _ := stepReq_polyTime
  have _ := stepCont_polyTime hh
  have hk_poly : PolyBounded (fun p : StepInput => (encStepInput p).length)
      (fun p => p.params.secParam) := by growth_poly
  have h2w : PolyBounded (fun p : StepInput => (encStepInput p).length)
      (fun p => 2 ^ width p.params.secParam) :=
    PolyBounded.of_polynomiallyBounded_comp (p := fun k => 2 ^ width k) hpow hk_poly
  exact (IsOraclePPTOn.iterateWith_spec (by realize_ppt)
    (by realize_ppt [wordInit, BitString.listRow])
    (by realize_ppt [wordStep]) StepInv
    stepInv_init (fun p i st _ hst next hnext => stepInv_step hash p i st hst next hnext)
    (by growth_poly [h2w, hk_poly])
    (fun p i st hi hst => length_encStepState_le width p i hi st hst)).1

include hh hw hpow in
private theorem isOraclePPT_oneHotReductionWord {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → OneHotAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B) :
    IsOraclePPT encBool (oneHotReductionWord hash width B) := by
  have _ := (isOraclePPTOn_iterateWordStep hh hw hpow).preprocess
    (input := encProd (encProd (encProd encUnary encBits) (encProd encBits encσ)) encBits)
    (prepare := fun p => ⟨⟨p.1.1.1, p.1.2.1⟩, p.2⟩) (by realize_ppt)
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt [oneHotReductionWord])

end Efficiency

/-! ### Fixed-oracle correspondence -/

section Correspondence

private theorem flatten_ofFn_labelBits_listRow (k m : ℕ) {w : List Bool}
    (hw : w.length = m * (k + 2)) :
    (List.ofFn fun i : Fin m =>
      labelBits (labelOfWord k (BitString.listRow (k + 2) i.val w))).flatten = w := by
  simpa only [labelBits_labelOfWord (BitString.length_listRow _ _ _),
    BitString.listRows, List.map_range_eq_ofFn] using BitString.flatten_listRows_of_length hw

private theorem ofList_labelBits_zero (k : ℕ) :
    BitString.ofList (k + 2) (labelBits (0 : BitString (k + 1) × Bool)) = 0 := by
  rw [labelBits_zero]
  ext i
  simp [BitString.ofList, List.getD_eq_getElem?_getD, Bool.zero_eq_false]

private theorem ofList_labelBits_add {k : ℕ} (u v : BitString (k + 1) × Bool) :
    BitString.ofList (k + 2) (labelBits (u + v)) =
      BitString.ofList (k + 2) (labelBits u) + BitString.ofList (k + 2) (labelBits v) := by
  ext i
  have h1 : (labelBits u).length = k + 2 := length_labelBits u
  have h2 : (labelBits v).length = k + 2 := length_labelBits v
  simp [BitString.ofList, labelBits_add, List.getD_eq_getElem?_getD, h1, h2, Bool.add_eq_xor]

private theorem ofList_labelBits_sum {k m : ℕ} (f : Fin m → BitString (k + 1) × Bool) :
    BitString.ofList (k + 2) (labelBits (∑ i, f i)) =
      ∑ i, BitString.ofList (k + 2) (labelBits (f i)) := by
  induction m with
  | zero => simp [ofList_labelBits_zero]
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ofList_labelBits_add, ih]

private theorem labelBits_sum {k m : ℕ} (f : Fin m → BitString (k + 1) × Bool) :
    labelBits (∑ i, f i) = BitString.listXor (k + 2) (List.ofFn fun i => labelBits (f i)) := by
  rw [BitString.listXor_eq_ofFn_sum, ← ofList_labelBits_sum,
    BitString.ofFn_ofList (length_labelBits _)]

private theorem getD_flatMap_two {n : ℕ} (f : ℕ → List Bool × List Bool)
    {idx : ℕ} (hidx : idx < n) (b : Bool) :
    ((List.range n).flatMap fun j => [(f j).1, (f j).2]).getD (2 * idx + b.toNat) [] =
      if b then (f idx).2 else (f idx).1 := by
  induction n generalizing idx with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : idx < n
    · rw [List.getElem?_append_left (by rw [hlen]; cases b <;> simp <;> omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hlt
    · obtain rfl : idx = n := by omega
      rw [List.getElem?_append_right (by rw [hlen]; cases b <;> simp), hlen]
      cases b <;> simp

private def finIdx {m : ℕ} (j : Fin m → Bool) : ℕ :=
  BitString.binaryValue (List.ofFn j)

private theorem finIdx_lt {m : ℕ} (j : Fin m → Bool) : finIdx j < 2 ^ m := by
  simpa only [finIdx, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn j)

private theorem finIdx_injective {m : ℕ} : Function.Injective (@finIdx m) := by
  intro j j' h
  have hlen : (List.ofFn j).length = (List.ofFn j').length := by simp
  have hlist := BitString.binaryValue_injective_of_length_eq hlen h
  funext i
  simpa using congrArg (fun l => l.getD i.val false) hlist

private theorem finIdx_snoc {t : ℕ} (j : Fin (t + 2) → Bool) :
    finIdx j = 2 * finIdx (Fin.init j) + (j (Fin.last (t + 1))).toNat := by
  have hj : List.ofFn j = List.ofFn (Fin.init j) ++ [j (Fin.last (t + 1))] := by
    conv_lhs => rw [← Fin.snoc_init_self j]
    rw [List.ofFn_succ' (Fin.snoc (Fin.init j) (j (Fin.last (t + 1)))), List.concat_eq_append]
    simp
  rw [finIdx, hj, BitString.binaryValue_snoc]
  rfl

private noncomputable def finIdxEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective (fun j => ⟨finIdx j, finIdx_lt j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => finIdx_injective (congrArg Fin.val h), by simp⟩)

private theorem stepYsMasked_otherSum (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x_t : Fin (t + 1) → Bool)
    (E : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool) (evalLabels : List (List Bool))
    (hlen : evalLabels.length = 2 ^ (t + 1))
    (hmap : ∀ j : Fin (t + 1) → Bool, evalLabels.getD (finIdx j) [] = labelBits (E j)) :
    (∀ j : Fin (t + 1) → Bool,
      (stepYsMasked hash k t (finIdx x_t) evalLabels).getD (finIdx j) [] =
        labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j))) ∧
    BitString.listXor (k + 2) (stepYsMasked hash k t (finIdx x_t) evalLabels) =
      labelBits (∑ j ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E j) (stepTweak k t j)) := by
  have hysM : ∀ j : Fin (t + 1) → Bool,
      (stepYsMasked hash k t (finIdx x_t) evalLabels).getD (finIdx j) [] =
        labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)) := by
    intro j
    have hj : finIdx j < evalLabels.length := by rw [hlen]; exact finIdx_lt j
    rw [stepYsMasked, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    have hidx : finIdx j = finIdx x_t ↔ j = x_t := ⟨fun h => finIdx_injective h, fun h => h ▸ rfl⟩
    by_cases hjx : j = x_t
    · simp only [hjx, ↓reduceIte, labelBits_zero]
    · simp only [hidx, hjx, ↓reduceIte]
      rw [hmap j, CCR.atLevel, labelBits_labelOfWord_eq_take,
        show List.ofFn (stepTweak k t j) = BitString.lowBits k t from by
          simp [stepTweak, BitString.ofFn_ofList (BitString.length_lowBits k t)]]
  refine ⟨hysM, ?_⟩
  have hlenM : (stepYsMasked hash k t (finIdx x_t) evalLabels).length = 2 ^ (t + 1) := by
    simp [stepYsMasked, hlen]
  have hlist : stepYsMasked hash k t (finIdx x_t) evalLabels =
      List.ofFn fun idx : Fin (2 ^ (t + 1)) =>
        labelBits (let j := (finIdxEquiv (t + 1)).symm idx
          if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)) := by
    refine List.ext_getElem (by simp [hlenM]) fun idx h1 _ => ?_
    have hidx : idx < 2 ^ (t + 1) := by omega
    have hget := hysM ((finIdxEquiv (t + 1)).symm ⟨idx, hidx⟩)
    have hval : finIdx ((finIdxEquiv (t + 1)).symm ⟨idx, hidx⟩) = idx :=
      congrArg Fin.val ((finIdxEquiv (t + 1)).apply_symm_apply ⟨idx, hidx⟩)
    rw [hval] at hget
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_ofFn] using hget
  rw [hlist, ← labelBits_sum]
  congr 1
  let g : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool :=
    fun j => if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)
  change (∑ idx, g ((finIdxEquiv (t + 1)).symm idx)) = _
  rw [Equiv.sum_comp (finIdxEquiv (t + 1)).symm g, ← Finset.add_sum_erase _ _ (Finset.mem_univ x_t)]
  simp only [g, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

private theorem listXor_two_labelBits (k : ℕ) (u v : BitString (k + 1) × Bool) :
    BitString.listXor (k + 2) [labelBits u, labelBits v] = labelBits (u + v) := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  have h2 : [labelBits u, labelBits v] = List.ofFn ![labelBits u, labelBits v] := by
    simp [List.ofFn_succ]
  rw [h2]
  change BitString.listXor (k + 2) (List.ofFn fun i : Fin 2 => labelBits (![u, v] i)) = _
  rw [← labelBits_sum, Fin.sum_univ_two]
  rfl

private theorem labelBits_evalStep (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x_t : Fin (t + 1) → Bool)
    (aNew rVal : BitString (k + 1) × Bool)
    (E : (Fin (t + 1) → Bool) → BitString (k + 1) × Bool)
    (evalLabels ysMasked ys : List (List Bool))
    (hlen : evalLabels.length = 2 ^ (t + 1))
    (hmap : ∀ j : Fin (t + 1) → Bool, evalLabels.getD (finIdx j) [] = labelBits (E j))
    (hysM : ∀ j : Fin (t + 1) → Bool, ysMasked.getD (finIdx j) [] =
      labelBits (if j = x_t then 0 else CCR.atLevel hash k (E j) (stepTweak k t j)))
    (hys_eq : ys = stepYs (labelBits rVal) (finIdx x_t) evalLabels ysMasked) :
    let sumOther := ∑ j ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E j) (stepTweak k t j)
    let ct := aNew + rVal + sumOther
    let nextE := evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) t) x_t aNew ct E
    ∀ j' : Fin (t + 2) → Bool,
      (stepNextEval k evalLabels ys).getD (finIdx j') [] = labelBits (nextE j') := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  dsimp only
  intro j'
  let j := Fin.init j'
  let b := j' (Fin.last (t + 1))
  have hj : finIdx j < evalLabels.length := by rw [hlen]; exact finIdx_lt j
  have hy : ∀ j' : Fin (t + 1) → Bool, j' = x_t → ys.getD (finIdx j') [] = labelBits rVal := by
    intro j' hj'
    have hjlt : finIdx j' < evalLabels.length := by rw [hlen]; exact finIdx_lt j'
    rw [hys_eq, stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjlt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    subst hj'; simp
  have hy_ne : ∀ j' : Fin (t + 1) → Bool, j' ≠ x_t →
      ys.getD (finIdx j') [] = labelBits (CCR.atLevel hash k (E j') (stepTweak k t j')) := by
    intro j' hj'
    have hjlt : finIdx j' < evalLabels.length := by rw [hlen]; exact finIdx_lt j'
    rw [hys_eq, stepYs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjlt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    split_ifs with heq
    · exact absurd (finIdx_injective heq) hj'
    · rw [hysM j']
      split_ifs
      · contradiction
      · rfl
  have hsum : aNew + (aNew + rVal +
      ∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i)) +
      ∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i) = rVal := by
    calc _ = (aNew + aNew) + rVal +
        ((∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i)) +
         (∑ i ∈ Finset.univ.erase x_t, CCR.atLevel hash k (E i) (stepTweak k t i))) := by abel
      _ = rVal := by rw [ZModModule.add_self, ZModModule.add_self, zero_add, add_zero]
  have hget := getD_flatMap_two (fun idx =>
    (BitString.listXor (k + 2) [evalLabels.getD idx [], ys.getD idx []], ys.getD idx [])) hj b
  rw [finIdx_snoc, stepNextEval, hget]
  dsimp only [evalStep, hashAt]
  by_cases hjx : j = x_t <;> cases hb : b
  · have hb' : j' (Fin.last (t + 1)) = false := hb
    have hjx' : Fin.init j' = x_t := hjx
    simp only [hb', Bool.false_eq_true, ↓reduceIte, hjx', hsum, hmap j, hy j hjx]
    rw [hjx, listXor_two_labelBits]
  · have hb' : j' (Fin.last (t + 1)) = true := hb
    have hjx' : Fin.init j' = x_t := hjx
    simp only [hb', ↓reduceIte, hjx', hsum, hy j hjx]
  · have hb' : j' (Fin.last (t + 1)) = false := hb
    have hjx' : Fin.init j' ≠ x_t := hjx
    simp only [hb', Bool.false_eq_true, ↓reduceIte, hjx', hmap j, hy_ne j hjx,
      listXor_two_labelBits]
    rfl
  · have hb' : j' (Fin.last (t + 1)) = true := hb
    have hjx' : Fin.init j' ≠ x_t := hjx
    simp only [hb', ↓reduceIte, hjx', hy_ne j hjx]
    rfl

private def StepRel (k t : ℕ) (x : List Bool)
    (prev : (Fin t → BitString (k + 1) × Bool) ×
      ((Fin (t + 1) → Bool) → BitString (k + 1) × Bool))
    (st : StepState) : Prop :=
  st.pos.step = t ∧
    st.pos.hot = finIdx (BitString.ofList (t + 1) x) ∧
    st.evalLabels.length = 2 ^ (t + 1) ∧
    (∀ j : Fin (t + 1) → Bool, st.evalLabels.getD (finIdx j) [] = labelBits (prev.2 j)) ∧
    st.ciphertexts = List.ofFn fun i : Fin t => labelBits (prev.1 i)

private theorem take_append_replicate_eq_labelBits (k : ℕ) (raw : List Bool) :
    (raw.take (k + 2) ++ List.replicate (k + 2) false).take (k + 2) =
      labelBits (labelOfWord k raw) := by
  rw [← labelBits_labelOfWord_eq_take, labelOfWord_take]

private theorem ofList_init (c : ℕ) (x : List Bool) :
    Fin.init (BitString.ofList (c + 2) x) = BitString.ofList (c + 1) x := by
  ext i; simp [Fin.init, BitString.ofList]

private theorem stepCont_rel (hash : List Bool → List Bool → List Bool)
    (k t : ℕ) (x A raw : List Bool) (st : StepState)
    (prev : (Fin t → BitString (k + 1) × Bool) ×
      ((Fin (t + 1) → Bool) → BitString (k + 1) × Bool))
    (hrel : StepRel k t x prev st) :
    let x_t : Fin (t + 1) → Bool := BitString.ofList (t + 1) x
    let aNew := labelOfWord k (BitString.listRow (k + 2) (t + 1) A)
    let rVal := labelOfWord k raw
    let ct := aNew + rVal + ∑ j ∈ Finset.univ.erase x_t,
      CCR.atLevel hash k (prev.2 j) (stepTweak k t j)
    let nextE := evalStep (hashAt (CCR.atLevel hash k) (stepTweak k) t) x_t aNew ct prev.2
    ((), stepReq ⟨⟨k, x⟩, A⟩ st) =
      (CCR.codec k).encodeQuery ⟨prev.2 x_t, stepTweak k t x_t, x.getD (t + 1) false⟩ ∧
    StepRel k (t + 1) x (Fin.snoc (α := fun _ => _) prev.1 ct, nextE)
      (stepCont hash ⟨⟨k, x⟩, A⟩ st (raw.take (k + 2))) := by
  rcases hrel with ⟨hst1, hstHot, hstLen, hstMap, hstCts⟩
  dsimp only
  set x_t : Fin (t + 1) → Bool := BitString.ofList (t + 1) x
  set aNew := labelOfWord k (BitString.listRow (k + 2) (t + 1) A)
  set rVal := labelOfWord k raw
  set xNew := x.getD (t + 1) false
  set ct := aNew + rVal + ∑ j ∈ Finset.univ.erase x_t,
    CCR.atLevel hash k (prev.2 j) (stepTweak k t j)
  have hreq : ((), stepReq ⟨⟨k, x⟩, A⟩ st) =
      (CCR.codec k).encodeQuery ⟨prev.2 x_t, stepTweak k t x_t, xNew⟩ := by
    refine Prod.ext rfl ?_
    simp only [stepReq, hst1, hstHot, hstMap x_t, CCR.codec]
    congr 1
    · rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [show List.ofFn (stepTweak k t x_t) = BitString.lowBits k t from by
        simp [stepTweak, BitString.ofFn_ofList (BitString.length_lowBits k t)]]
  obtain ⟨hysM, hotherSum⟩ := stepYsMasked_otherSum hash k t x_t prev.2 st.evalLabels hstLen hstMap
  have hr : ((raw.take (k + 2) ++ List.replicate (k + 2) false).take (k + 2)) = labelBits rVal :=
    take_append_replicate_eq_labelBits k raw
  have hctWord : BitString.listXor (k + 2)
      [BitString.listRow (k + 2) (t + 1) A, labelBits rVal,
        BitString.listXor (k + 2) (stepYsMasked hash k t (finIdx x_t) st.evalLabels)] =
        labelBits ct := by
    rw [← labelBits_labelOfWord (BitString.length_listRow (k + 2) (t + 1) A), hotherSum]
    change BitString.listXor (k + 2) (List.ofFn fun i : Fin 3 =>
      labelBits (![aNew, rVal, _] i)) = _
    rw [← labelBits_sum, Fin.sum_univ_three]
    rfl
  have hhot : 2 * st.pos.hot + (if xNew then 1 else 0) = finIdx (BitString.ofList (t + 2) x) := by
    rw [hstHot, finIdx_snoc]
    have hinit : Fin.init (BitString.ofList (t + 2) x) = x_t := ofList_init t x
    have hlast : (BitString.ofList (t + 2) x) (Fin.last (t + 1)) = xNew := by
      simp [xNew, BitString.ofList]
    rw [hinit, hlast]
    cases xNew <;> simp
  have hcts' : st.ciphertexts ++ [labelBits ct] =
      List.ofFn fun i : Fin (t + 1) =>
        labelBits ((Fin.snoc (α := fun _ => _) prev.1 ct) i) := by
    rw [hstCts, ← List.concat_eq_append, List.ofFn_succ' (fun i : Fin (t + 1) =>
      labelBits ((Fin.snoc (α := fun _ => _) prev.1 ct) i))]
    simp [Fin.snoc_last]
  refine ⟨hreq, by simp [stepCont, hst1], by dsimp only [stepCont]; rw [hst1]; exact hhot,
    by simp [stepCont, stepNextEval, hstLen, pow_succ', Nat.mul_comm], ?_, ?_⟩
  · simpa only [stepCont, hst1, hstHot, hr] using
      labelBits_evalStep hash k t x_t aNew rVal prev.2 st.evalLabels
        (stepYsMasked hash k t (finIdx x_t) st.evalLabels) _ hstLen hstMap hysM rfl
  · simp only [stepCont, hst1, hstHot, hr, hctWord, hcts']

private theorem runWith_iterate_wordStep {State β : Type}
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (x A : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (c : ℕ) (s : State)
    (cont : StepState × State → PMF β)
    (cont' : ((Fin c → BitString (k + 1) × Bool) ×
        ((Fin (c + 1) → Bool) → BitString (k + 1) × Bool)) × State → PMF β)
    (hcont : ∀ prev st s', StepRel k c x prev st → cont (st, s') = cont' (prev, s')) :
    (ProbOracleComp.runWith oracle
        (OracleComp.iterate c (wordStep hash ⟨⟨k, x⟩, A⟩) (wordInit ⟨⟨k, x⟩, A⟩)) s).bind cont =
      (ProbOracleComp.runWith
        (fun q s' => (oracle ((CCR.codec k).encodeQuery q) s').map
          fun p => (labelOfWord k p.1, p.2))
        (oracleSteps (CCR.atLevel hash k) (stepTweak k) c (BitString.ofList (c + 1) x)
          (fun i => labelOfWord k (BitString.listRow (k + 2) i A))) s).bind cont' := by
  induction c generalizing β with
  | zero =>
    simp only [OracleComp.iterate_zero, oracleSteps, ProbOracleComp.runWith_pure, PMF.pure_bind]
    refine hcont _ _ s ⟨rfl, ?_, by simp [wordInit], ?_, by simp [wordInit]⟩
    · simp only [wordInit, finIdx, BitString.binaryValue, BitString.ofList, List.ofFn_succ,
        List.ofFn_zero, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
        Fin.val_cast, Fin.val_zero, List.getD_eq_getElem?_getD]
      cases x[0]?.getD false <;> rfl
    · intro j
      have hj : finIdx j = (j 0).toNat := by
        simp [finIdx, BitString.binaryValue, List.ofFn_succ, List.ofFn_zero]
      simp only [wordInit, Fin.val_zero, hj,
        labelBits_labelOfWord (BitString.length_listRow (k + 2) 0 A)]
      cases j 0 <;> rfl
  | succ c ih =>
    simp only [OracleComp.iterate_succ, oracleSteps, ProbOracleComp.runWith_bind, PMF.bind_bind]
    have hinitA : Fin.init (fun i : Fin (c + 2) => labelOfWord k (BitString.listRow (k + 2) i A)) =
        fun i : Fin (c + 1) => labelOfWord k (BitString.listRow (k + 2) i A) := rfl
    rw [ofList_init, hinitA]
    refine ih _ _ fun prev st s' hrel => ?_
    simp only [wordStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pmf_norm]
    have hreq := (stepCont_rel hash k c x A [] st prev hrel).1
    have hlastX : BitString.ofList (c + 2) x (Fin.last (c + 1)) = x.getD (c + 1) false := by
      simp [BitString.ofList]
    rw [hreq, hlastX]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨raw, s''⟩ _ => ?_
    simpa only [Function.comp_def, Prod.map_apply, id_eq, PMF.pure_bind, Fin.val_last] using
      hcont _ _ s'' (stepCont_rel hash k c x A raw st prev hrel).2

private theorem runWith_oneHotReductionWord_eq {σ State : Type}
    (hash : List Bool → List Bool → List Bool) (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ)
    (k : ℕ) (aux : List Bool) (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle (oneHotReductionWord hash width B k aux) s =
      ProbOracleComp.runWith oracle (oneHotReduction hash width B k aux) s := by
  simp only [oneHotReductionWord, oneHotReduction, ProbOracleComp.runWith_sample_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨x, st⟩ _ => ?_
  dsimp only
  split_ifs with hguard
  · simp only [ProbOracleComp.runWith_simulate, BinaryToOneHot.reduction,
      ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList, ProbComp.eval_uniform]
    conv_rhs =>
      rw [← uniformList_map_labelOfWord k (width k + 1), PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun A hA => ?_
    have hAlen : A.length = (width k + 1) * (k + 2) :=
      BitString.length_of_mem_support_uniformList hA
    have hdec : (fun q => ProbOracleComp.runWith oracle
        (labelOfWord k <$> ProbOracleComp.query ((CCR.codec k).encodeQuery q))) =
        fun q s' => (oracle ((CCR.codec k).encodeQuery q) s').map
          fun p => (labelOfWord k p.1, p.2) := by
      funext q s'
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    simp only [hdec, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, Function.comp_def]
    refine runWith_iterate_wordStep hash k x A oracle (width k) s _ _
      fun prev finalState s' hrel => ?_
    simp only [hrel.2.2.2.2, oneHotViewWord, flatten_ofFn_labelBits_listRow k (width k + 1) hAlen]
  · rfl

/-- **Uniform strict oracle-PPT efficiency of `oneHotReduction`.** Whenever `hash` is
polynomial-time, `width` is computable in unary polynomial time with `2 ^ width k` polynomially
bounded, and `B` is uniform strict PPT, `oneHotReduction hash width B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_oneHotReduction {hash : List Bool → List Bool → List Bool} {width : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hpow : PolynomiallyBounded (fun k => 2 ^ width k))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → OneHotAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B) :
    IsOraclePPT encBool (oneHotReduction hash width B) :=
  (isOraclePPT_oneHotReductionWord hh hw hpow hB).congr fun k aux _ oracle s =>
    runWith_oneHotReductionWord_eq hash width B k aux oracle s

/-- **Word-to-typed correspondence.** Against every fixed oracle `O`, running the word reduction
at parameter `k` through `CCR.codec k` runs `B.choose ()` and, when `x.length = width k + 1` and
`width k ≤ 2 ^ k`, runs `BinaryToOneHot.reduction` with `CCR.atLevel hash k` and `stepTweak k`
on `BitString.ofList (width k + 1) x` and `B`'s guess on `oneHotViewWord`; otherwise it runs `B`'s
guess on `none`. -/
private theorem eval_run_oneHotReduction {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    ProbComp.eval (((CCR.codec k).adapt (oneHotReduction hash width B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (x, st) =>
        if x.length = width k + 1 ∧ width k ≤ 2 ^ k then
          ProbComp.eval ((BinaryToOneHot.reduction (CCR.atLevel hash k) (stepTweak k) (width k)
            (BitString.ofList (width k + 1) x)
            (fun view => (B k).guess st (some (oneHotViewWord view)))).run fun q => pure (O q))
        else ProbComp.eval ((B k).guess st none) := by
  simp only [oneHotReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
  dsimp only
  split_ifs
  · rw [OracleCodec.adapt_simulate_id (CCR.codec k) (fun _ => labelOfWord k)
      (fun _ => labelOfWord_labelBits)]
  · simp only [OracleCodec.adapt_sample, ProbOracleComp.run_sample]

end Correspondence

/-! ### Asymptotic obliviousness -/

section Asymptotic

private theorem eval_oneHotSimWord (k n : ℕ) :
    ProbComp.eval (oneHotSimWord k n) =
      (ProbComp.eval (BinaryToOneHot.simulate (L := BitString (k + 1) × Bool) n)).map
        oneHotViewWord := by
  have hmul : (2 * n + 1) * (k + 2) = (n + 1) * (k + 2) + n * (k + 2) := by ring
  rw [oneHotSimWord, BitString.eval_sampleList, hmul, BitString.uniformList_add]
  simp only [BinaryToOneHot.simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.map_bind, ← uniformList_map_labelOfWord k (n + 1), PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun wA hwA => ?_
  dsimp only [Function.comp_def]
  rw [PMF.map_bind, ← uniformList_map_labelOfWord k n, PMF.bind_map, ← PMF.bind_pure_comp]
  simp only [Function.comp_def, PMF.map, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun wCt hwCt => ?_
  have hwA' : wA.length = (n + 1) * (k + 2) := BitString.length_of_mem_support_uniformList hwA
  have hwCt' : wCt.length = n * (k + 2) := BitString.length_of_mem_support_uniformList hwCt
  simp only [oneHotViewWord, flatten_ofFn_labelBits_listRow k (n + 1) hwA',
    flatten_ofFn_labelBits_listRow k n hwCt']

/-- Whenever `width k ≤ 2 ^ k`, the word obliviousness advantage equals the finite CCR advantage
of `oneHotReduction` read through `CCR.codec k`. -/
theorem oneHotObvAdvantage_eq {σ : Type} (hash : List Bool → List Bool → List Bool)
    (width : ℕ → ℕ) (B : ℕ → OneHotAdversary σ) {k : ℕ} (hw : width k ≤ 2 ^ k) :
    oneHotObvAdvantage hash width B k =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (oneHotReduction hash width B k [])) := by
  let _ : Module (ZMod 2) Bool := Module.compHom Bool BitString.bitEquiv.toRingHom
  have hreal : ProbComp.eval (PRF.realExperiment
      (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
      ((CCR.codec k).adapt (oneHotReduction hash width B k []))) =
      oneHotRealExperiment hash width B k := by
    simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_oneHotReduction, hw, and_true]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
    dsimp only
    split_ifs
    · rw [← realGame_reduction (CCR.atLevel hash k) (stepTweak k) CCR.offset (width k)
        (BitString.ofList (width k + 1) x)]
      simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    · rw [PMF.bind_const]
  have hideal : ProbComp.eval (PRF.idealExperiment
      ((CCR.codec k).adapt (oneHotReduction hash width B k []))) =
      oneHotSimExperiment width B k := by
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_oneHotReduction, hw, and_true]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ⟨x, st⟩ => ?_)
    dsimp only
    split_ifs
    · have hid := idealGame_reduction (CCR.atLevel hash k) (stepTweak k) (width k)
        (fun _ _ _ _ ht ht' => stepTweak_injective hw ht ht')
        (BitString.ofList (width k + 1) x)
        (fun view => (B k).guess st (some (oneHotViewWord view)))
      simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform] at hid
      rw [hid]
      simp only [simGame, eval_oneHotSimWord, ProbComp.eval_bind, PMF.bind_map]
      rfl
    · rw [PMF.bind_const]
  rw [oneHotObvAdvantage, CCR.advantage, PRF.advantage, hreal, hideal]

/-- This is this library's own asymptotic gadget-obliviousness theorem—in the standard model,
single-challenge, against uniform strict PPT two-stage adversaries and the fixed uniform word
simulator `oneHotSimWord`, under `CircularCorrelationRobust` ([ZahurRosulekEvans2015] Definition 1,
§4.1, p. 10, with `(k + 2)`-bit labels, `k`-bit step tweaks `lowBits k t`, and tweak-unique uniform
adversaries). It is **not** a formalization of [HeathKolesnikovNg2024] Theorem 3 (the full `logrow`
lookup-table garbling scheme), [Heath2024] Theorem 4 (general switch systems), or
`Scheme.ObvSimSecure` of [BellareHoangRogaway2012] (which applies to a full `Garbling.Scheme` with
`∀ B ∃ S`).

**Asymptotic obliviousness of logarithmic-width binary-to-one-hot garbling.** Under circular
correlation robustness of `hash`, for any unary-polytime width schedule `width` whose label budget
`fun k => 2 ^ width k` is polynomially bounded, no uniform strict PPT two-stage adversary
distinguishes real `bin-to-hot` views from uniform simulated view words with non-negligible
advantage. -/
theorem CircularCorrelationRobust.negligible_oneHotObvAdvantage
    {hash : List Bool → List Bool → List Bool} (hccr : CircularCorrelationRobust hash)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary)
    (hpow : PolynomiallyBounded fun k => 2 ^ width k) {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → OneHotAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encσ B) :
    Negligible fun k => oneHotObvAdvantage hash width B k := by
  have hCCR := hccr.negligible_advantage (isOraclePPT_oneHotReduction hccr.polyTime hw hpow hB)
    (isTweakUnique_oneHotReduction hash width B)
  negligible eventually (hpow.eventually_lt_two_pow.mono fun k hk =>
    (oneHotObvAdvantage_eq hash width B (Nat.lt_two_pow_self.le.trans hk.le)).le)

/-- This is this library's own asymptotic gadget-obliviousness theorem—in the standard model,
single-challenge, against uniform strict PPT two-stage adversaries and the fixed uniform word
simulator `oneHotSimWord`, under `CircularCorrelationRobust` ([ZahurRosulekEvans2015] Definition 1,
§4.1, p. 10, with `(k + 2)`-bit labels, `k`-bit step tweaks `lowBits k t`, and tweak-unique uniform
adversaries). It is **not** a formalization of [HeathKolesnikovNg2024] Theorem 3 (the full `logrow`
lookup-table garbling scheme), [Heath2024] Theorem 4 (general switch systems), or
`Scheme.ObvSimSecure` of [BellareHoangRogaway2012] (which applies to a full `Garbling.Scheme` with
`∀ B ∃ S`).

**Wrapped obliviousness statement:** logarithmic-width `bin-to-hot` satisfies `OneHotObvSecure`
under `CircularCorrelationRobust`. -/
theorem CircularCorrelationRobust.oneHotObvSecure {hash : List Bool → List Bool → List Bool}
    (hccr : CircularCorrelationRobust hash) {width : ℕ → ℕ}
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hpow : PolynomiallyBounded fun k => 2 ^ width k) : OneHotObvSecure hash width :=
  fun _ _ _ hB => CircularCorrelationRobust.negligible_oneHotObvAdvantage hccr hw hpow hB

end Asymptotic

end Cslib.Crypto.Garbling.BinaryToOneHot
