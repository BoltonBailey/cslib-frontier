/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.HVSZK
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Padding
import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Guessing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Statistical Difference is in honest-verifier statistical zero knowledge

Every promise problem polynomial-time many-one reducible to `StatisticalDifference (2 / 3) (1 / 3)`
belongs to `PromiseHVSZK` (`PromiseReducibleToSD_subset_PromiseHVSZK`), after the private-coin
guessing protocol of [SahaiVadhan2003]. In particular, `StatisticalDifference (2 / 3) (1 / 3)`,
every `StatisticalDifference α β` and `GeneralStatisticalDifference α β` with `0 ≤ β < α ^ 2` and
`0 ≤ α ≤ 1`, and every total language in `ReducibleToSD` admit honest-verifier statistical
zero-knowledge interactive proofs.

## Proof idea

Given a polynomial-time reduction `f : α → SDInstance` from `X` to
`StatisticalDifference (2 / 3) (1 / 3)`, the verifier first polarizes `f a` with error parameter
`k = (enc a).length + 3` (`SDInstance.computableInPolyTime_polarize_log`), producing an instance
`g a` at distance at least `1 - 2 ^ (-(|a| + 4))` on yes-instances and at most `2 ^ (-(|a| + 4))`
on no-instances. Polarizing with respect to the *source* input length `|a|` rather than `|f a|`
handles arbitrary polynomial-time reductions, including length-shrinking ones, with no honesty
hypothesis.

The explicit-coin verifier then reads two disjoint slices of length `(g a).inputs + 1` from its
polynomial-length private coin tape (ignoring any trailing padding bits). In each round it reads a
secret bit `b` and a seed `s`, sends `m = C_b(s)` to the prover, and checks that the first bit of
the reply is `b`, stopping early if the first round rejects.

* **Soundness:** Averaging over the uniform coin tape recovers
  `sequentialRepeat 2 (guessingRound ...)`. For an instance of distance `δ`, every prover succeeds
  with probability at most `(1 + δ) / 2` per round. At `δ ≤ ε ≤ 1 / 16`, two rounds accept with
  probability at most `(17 / 32) ^ 2 = 289 / 1024 ≤ 1 / 3`.
* **Honest-verifier simulation and completeness:** The deterministic stateless honest prover answers
  `[true]` when `C₁` puts strictly more mass on `m` than `C₀`, winning each round with probability
  `(1 + δ) / 2` and erring with probability `(1 - δ) / 2`. The strict PPT simulator samples the
  full uniform coin tape `r`, computes both round messages `m₁, m₂` from `(b₁, s₁)` and `(b₂, s₂)`,
  and emits `⟨r, [(m₁, [b₁]), (m₂, [b₂])], true⟩`. The simulated and real views agree whenever the
  honest prover guesses both bits, so a union bound (`CloseTo.bind_of_bad`) bounds their statistical
  distance by `1 - δ ≤ 2 ^ (-(|a| + 4))`. Since the simulated view always has `accepted = true`,
  projecting via `ExplicitCoinVerifier.map_accepted_view` immediately gives completeness at least
  `1 - 2 ^ (-(|a| + 4)) ≥ 15 / 16 ≥ 2 / 3`.

## Scope

This module is an independent library formulation of the membership direction of
`PromiseReducibleToSD = PromiseHVSZK` in the explicit-coin model of `Classes.HVSZK`. The converse
hardness direction (`PromiseHVSZK ⊆ PromiseReducibleToSD`), malicious-verifier `PromiseSZK`/`SZK`,
Entropy Difference, and closure under complement remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

## Main results

* `Cslib.Complexity.exists_hvszkProtocol_of_mem_PromiseReducibleToSD`: explicit-coin two-round
  protocol with completeness `≥ 1 - (1 / 2) ^ (|a| + 4)`, soundness `≤ 1 / 3`, and strict-PPT
  simulation error `≤ (1 / 2) ^ (|a| + 4)`.
* `Cslib.Complexity.PromiseReducibleToSD_subset_PromiseHVSZK`,
  `Cslib.Complexity.reducibleToSD_subset_HVSZK`: `PromiseReducibleToSD ⊆ PromiseHVSZK` and
  `ReducibleToSD ⊆ HVSZK`.
* `Cslib.Complexity.statisticalDifference_mem_PromiseHVSZK_of_lt_sq`,
  `Cslib.Complexity.statisticalDifference_mem_PromiseHVSZK`: `StatisticalDifference α β` (for
  `0 ≤ β < α ^ 2`, `0 ≤ α ≤ 1`) and `StatisticalDifference (2 / 3) (1 / 3)` lie in `PromiseHVSZK`.
* `Cslib.Complexity.generalStatisticalDifference_mem_PromiseHVSZK`: `GeneralStatisticalDifference`
  lies in `PromiseHVSZK` for all `0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`.

## References

* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Circuits Circuits.Boolean Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

section TwoRoundGuessing

/-- The message generated from one coin slice `u = b :: seed` for `x`. -/
private def sliceMsg (x : SDInstance) (u : List Bool) : List Bool :=
  evalCircuitOutputs (if u.headD false then x.right.code else x.left.code) (u.drop 1)

/-- One explicit-coin guessing round on coin slice `u`: send `sliceMsg x u` and accept when the
first bit of the prover's reply is `u.headD false`. -/
private def roundQuery (x : SDInstance) (u : List Bool) : WordQueryComp Unit Bool :=
  (fun reply => decide (reply = [u.headD false])) <$>
    (List.take 1 <$> OracleComp.query ((), sliceMsg x u))

/-- Two sequential explicit-coin guessing rounds on disjoint slices of `r`, stopping early on the
first rejection. -/
private def twoRoundQuery (x : SDInstance) (r : List Bool) : WordQueryComp Unit Bool :=
  let w := x.inputs + 1
  do
    let ok ← roundQuery x (r.take w)
    if ok then roundQuery x ((r.drop w).take w) else pure false

/-- The simulated view on a full coin tape `r`: both rounds succeed with the verifier's own secret
bits as the prover's replies. -/
private def simViewOn (x : SDInstance) (r : List Bool) : VerifierView :=
  let w := x.inputs + 1
  let u₁ := r.take w
  let u₂ := (r.drop w).take w
  ⟨r, [(sliceMsg x u₁, [u₁.headD false]), (sliceMsg x u₂, [u₂.headD false])], true⟩

/-- Averaging `roundQuery x u` over a uniform slice `u` of length `x.inputs + 1` matches
`guessingRound x.message` against every prover and state. -/
private theorem bind_uniformList_roundQuery (x : SDInstance) (P : Prover Unit) (s : P.State) :
    (BitString.uniformList (x.inputs + 1)).bind
        (fun u => P.run (OracleComp.interpret ProbOracleComp.query (roundQuery x u)) s) =
      P.run (guessingRound x.message) s := by
  rw [BitString.uniformList_succ, guessingRound, Prover.run_bind, Prover.run_sample,
    ProbComp.eval_uniform, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map, Prover.run_bind, Prover.run_sample, SDInstance.message_eq,
    ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun seed => ?_)
  simp only [Function.comp_apply, roundQuery, OracleComp.interpret_map,
    OracleComp.interpret_query, sliceMsg, SDInstance.circuit_code, List.headD_cons,
    List.drop_succ_cons, List.drop_zero, bind_pure_comp]
  rfl

/-- Splitting two disjoint prefix slices of width `w` from a uniform tape of length `L ≥ w + w`
yields two independent uniform slices of length `w`. -/
private theorem uniformList_bind_two_slices {β : Type*} {w L : ℕ} (hL : w + w ≤ L)
    (next : List Bool → List Bool → PMF β) :
    (BitString.uniformList L).bind (fun r => next (r.take w) ((r.drop w).take w)) =
      (BitString.uniformList w).bind fun u₁ => (BitString.uniformList w).bind (next u₁) := by
  have h : L = w + (w + (L - (w + w))) := by omega
  rw [h]
  simpa only [PMF.bind_const] using
    BitString.uniformList_bind_split3 w w (L - (w + w)) (fun u₁ u₂ _ => next u₁ u₂)

/-- Averaging `twoRoundQuery x r` over a uniform tape of length `L ≥ 2 * (x.inputs + 1)` has the
same acceptance probability as `sequentialRepeat 2 (guessingRound x.message)`. -/
private theorem acceptProb_twoRoundQuery (x : SDInstance) {L : ℕ}
    (hL : x.inputs + 1 + (x.inputs + 1) ≤ L) (P : Prover Unit) :
    acceptProb (do
        let r ← ProbOracleComp.sample (BitString.sampleList L)
        OracleComp.interpret ProbOracleComp.query (twoRoundQuery x r)) P =
      acceptProb (sequentialRepeat 2 (guessingRound x.message)) P := by
  simp only [acceptProb, Prover.run_bind, Prover.run_sample, BitString.eval_sampleList,
    PMF.bind_map, Function.comp_def, twoRoundQuery]
  congr 2
  rw [uniformList_bind_two_slices hL (fun u₁ u₂ => P.run (OracleComp.interpret ProbOracleComp.query
    (roundQuery x u₁ >>= fun ok => if ok then roundQuery x u₂ else pure false)) P.init)]
  simp only [OracleComp.interpret_bind, Prover.run_bind, sequentialRepeat]
  rw [← bind_uniformList_roundQuery x P P.init, PMF.bind_bind]
  pmf_swap with u₁ res
  rcases res with ⟨_ | _, s⟩
  · simp [PMF.bind_const]
  · simp only [↓reduceIte, bind_uniformList_roundQuery, Prover.run_bind]
    exact (PMF.bind_pure _).symm.trans
      (congrArg (PMF.bind _) (funext fun (ok₂, _) => by cases ok₂ <;> rfl))

/-- The probability that `x.bestGuess` errs on one uniform coin slice is `(1 - x.distance) / 2`. -/
private theorem toOuterMeasure_badSlice (x : SDInstance) :
    (BitString.uniformList (x.inputs + 1)).toOuterMeasure
        {u | x.bestGuess (sliceMsg x u) ≠ u.headD false} =
      ENNReal.ofReal ((1 - x.distance) / 2) := by
  have hgood : (BitString.uniformList (x.inputs + 1)).toOuterMeasure
      {u | x.bestGuess (sliceMsg x u) = u.headD false} =
      acceptProb (guessingRound x.message) x.best := by
    rw [← Probability.PMF.map_decide_apply_true, acceptProb, ← bind_uniformList_roundQuery,
      PMF.map_bind, ← PMF.bind_pure_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg (PMF.bind _) (funext fun u => ?_))) true
    simp [roundQuery, SDInstance.best, Prover.stateless, Prover.run_map, StateT.run]
  have hle : acceptProb (guessingRound x.message) x.best ≤ 1 := PMF.coe_le_one _ _
  have hnn : 0 ≤ (1 - x.distance) / 2 := by linarith [x.distance_le_one]
  change (BitString.uniformList _).toOuterMeasure {u | _ = _}ᶜ = _
  rw [Probability.PMF.toOuterMeasure_compl, hgood]
  ennreal_to_real
  linarith [SDInstance.round_probability_best x]

/-- The simulated view on a uniform tape of length `L ≥ 2 * (x.inputs + 1)` is within statistical
distance `1 - x.distance` of the real view of `twoRoundQuery x` against `x.best`. -/
private theorem closeTo_simViewOn (x : SDInstance) {L : ℕ}
    (hL : x.inputs + 1 + (x.inputs + 1) ≤ L) :
    CloseTo ((BitString.uniformList L).map (simViewOn x))
      ((BitString.uniformList L).bind fun r =>
        ((OracleComp.interpret (OracleComp.withTranscript x.best.respond)
          (twoRoundQuery x r)).run (x.best.init, [])).map fun (acc, _, tr) =>
            VerifierView.mk r (tr.map fun ⟨(_, m), y⟩ => (m, y)).reverse acc)
      (ENNReal.ofReal (1 - x.distance)) := by
  let w := x.inputs + 1
  let bad₁ : Set (List Bool) := {u | x.bestGuess (sliceMsg x u) ≠ u.headD false}
  let bad : Set (List Bool) :=
    (fun r : List Bool => r.take w) ⁻¹' bad₁ ∪ (fun r : List Bool => (r.drop w).take w) ⁻¹' bad₁
  rw [← PMF.bind_pure_comp]
  refine (CloseTo.bind_of_bad (BitString.uniformList L) bad (δ := 0) fun r _ hr => ?_).mono ?_
  · simp only [bad, bad₁, w, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
      not_not] at hr
    have hround (u : List Bool) (hu : x.bestGuess (sliceMsg x u) = u.headD false)
        (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)) :
        (OracleComp.interpret (OracleComp.withTranscript x.best.respond)
          (roundQuery x u)).run (x.best.init, tr) =
          PMF.pure (α := Bool × x.best.State ×
              OracleComp.Transcript (fun _ : Unit × List Bool => List Bool))
            (true, x.best.init, ⟨((), sliceMsg x u), [u.headD false]⟩ :: tr) := by
      simp only [roundQuery, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      change PMF.map _ (PMF.map _ ((OracleComp.withTranscript x.best.respond
        ((), sliceMsg x u)).run (x.best.init, tr))) = _
      simp [OracleComp.withTranscript, SDInstance.best, Prover.stateless, StateT.run, hu]
    rw [Function.comp_apply, twoRoundQuery]
    dsimp only
    rw [OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
      hround _ hr.1, PMF.pure_bind]
    dsimp only
    rw [ite_eq_left rfl, hround _ hr.2, PMF.pure_map]
    simp [simViewOn]
  · have hslice₂ : (BitString.uniformList L).map (fun r => (r.drop w).take w) =
        BitString.uniformList w := by
      rw [← PMF.bind_pure_comp]
      simpa only [Function.comp_def, PMF.bind_const, PMF.bind_pure] using
        uniformList_bind_two_slices hL (fun _ u₂ => PMF.pure u₂)
    have hnn : 0 ≤ (1 - x.distance) / 2 := by linarith [x.distance_le_one]
    rw [add_zero]
    refine (MeasureTheory.measure_union_le _ _).trans_eq ?_
    rw [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
      BitString.uniformList_take (by omega), hslice₂, toOuterMeasure_badSlice,
      ← ENNReal.ofReal_add hnn hnn]
    exact congrArg ENNReal.ofReal (by ring)

/-- `sliceMsg` is computable in polynomial time from an `SDInstance` and a coin slice. -/
private theorem computableInPolyTime_sliceMsg {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => sliceMsg (g a) (u a)) enc encBits := by
  have hparts := SDInstance.computableInPolyTime_parts hg
  exact computableInPolyTime_evalCircuitOutputs
    (((ComputableInPolyTime.headD (encA := encBool) false).comp hu).ite'
      hparts.snd'.snd' hparts.snd'.fst')
    (by polytime)

/-- One lifted `roundQuery` is strict oracle PPT from an `SDInstance` and a coin slice. -/
private theorem isOraclePPTOn_roundQuery {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (roundQuery (g a) (u a))) := by
  have hmsg := computableInPolyTime_sliceMsg hg hu
  have hbit : ComputableInPolyTime (fun a => [(u a).headD false]) enc encBits :=
    ((ComputableInPolyTime.headD (encA := encBool) false).comp hu).of_enc_eq fun _ => rfl
  simp only [roundQuery, OracleComp.interpret_map, OracleComp.interpret_query]
  realize_ppt

/-- Both coin slices of width `(g p.1).inputs + 1` are polynomial-time in `(p.1, p.2)`. -/
private theorem computableInPolyTime_slices {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    ComputableInPolyTime (fun p : α × List Bool => p.2.take ((g p.1).inputs + 1))
        (encProd enc encBits) encBits ∧
      ComputableInPolyTime
        (fun p : α × List Bool => (p.2.drop ((g p.1).inputs + 1)).take ((g p.1).inputs + 1))
        (encProd enc encBits) encBits := by
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := by polytime
  have hin := (SDInstance.computableInPolyTime_parts hg').fst'.fst'
  constructor
  · polytime
  · polytime

/-- One simulated transcript pair `(sliceMsg, [headD false])` is polynomial-time. -/
private theorem computableInPolyTime_roundEntry {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => (sliceMsg (g a) (u a), [(u a).headD false]))
      enc (encProd encBits encBits) :=
  (computableInPolyTime_sliceMsg hg hu).prod
    (((ComputableInPolyTime.headD (encA := encBool) false).comp hu).of_enc_eq fun _ => rfl)

/-- `twoRoundQuery` is deterministic oracle polynomial-time when `g` is polynomial-time. -/
private theorem isOraclePolyTimeOn_twoRoundQuery {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    IsOraclePolyTimeOn (encProd enc encBits) encBool
      (fun p => twoRoundQuery (g p.1) p.2) := by
  apply IsOraclePPTOn.isOraclePolyTimeOn
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := by polytime
  obtain ⟨hu₁, hu₂⟩ := computableInPolyTime_slices hg
  have hr₁ := isOraclePPTOn_roundQuery hg' hu₁
  have hr₂ := isOraclePPTOn_roundQuery hg' hu₂
  simp only [twoRoundQuery, OracleComp.interpret_bind,
    apply_ite (OracleComp.interpret ProbOracleComp.query), OracleComp.interpret_pure]
  realize_ppt

/-- `simViewOn` is computable in polynomial time when `g` is polynomial-time. -/
private theorem computableInPolyTime_simViewOn {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    ComputableInPolyTime (fun p : α × List Bool => simViewOn (g p.1) p.2)
      (encProd enc encBits) encVerifierView := by
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := hg.comp (.fst _ _)
  obtain ⟨hu₁, hu₂⟩ := computableInPolyTime_slices hg
  have he₁ := computableInPolyTime_roundEntry hg' hu₁
  have he₂ := computableInPolyTime_roundEntry hg' hu₂
  exact encVerifierView_mk_polyTime (.snd _ _) (by polytime) (.const true)

/-- Coercing `(1 / 2 : ℝ) ^ n` into `ℝ≥0∞`. -/
private theorem ofReal_half_pow (n : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ≥0∞) ^ n := by
  simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

end TwoRoundGuessing

/-- Every promise problem in `PromiseReducibleToSD enc` has a two-round explicit-coin interactive
proof with completeness at least `1 - (1 / 2) ^ (|a| + 4)`, soundness error at most `1 / 3` against
all provers, and a uniform strict PPT simulator whose output is within statistical distance
`(1 / 2) ^ (|a| + 4)` of the honest verifier's view on every yes-instance. -/
theorem exists_hvszkProtocol_of_mem_PromiseReducibleToSD {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (hX : X ∈ PromiseReducibleToSD enc) :
    ∃ (V : ExplicitCoinVerifier enc) (P : α → Prover Unit) (S : α → ProbComp VerifierView),
      IsPPTOn enc encVerifierView S ∧
      (∀ a ∈ X.yes,
        1 - (1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4) ≤ acceptProb (V.toIP a) (P a)) ∧
      (∀ a ∈ X.no, ∀ P', acceptProb (V.toIP a) P' ≤ 1 / 3) ∧
      (∀ a ∈ X.yes, CloseTo (ProbComp.eval (S a)) (V.view a (P a))
        ((1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4))) := by
  obtain ⟨f, hf, hyes, hno⟩ := hX
  obtain ⟨m, b, -, -, -, hpol⟩ := SDInstance.exists_polarize (α := 2 / 3) (β := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let K : α → ℕ := fun a => (enc a).length + 3
  have hK : ComputableInPolyTime K enc encUnary := by
    have := ComputableInPolyTime.encoding_length enc
    polytime [K]
  let g : α → SDInstance := fun a =>
    (f a).polarize (m * (Nat.log 2 (K a + 1) + 1) - 1) (2 ^ (b * (Nat.log 2 (K a + 1) + 1))) (K a)
  have hg : ComputableInPolyTime g enc encSDInstance :=
    SDInstance.computableInPolyTime_polarize_log m b hf hK
  have hneed : ComputableInPolyTime (fun a => (g a).inputs + 1 + ((g a).inputs + 1))
      enc encUnary := by
    have := (SDInstance.computableInPolyTime_parts hg).fst'.fst'
    polytime
  obtain ⟨p, hp⟩ := hneed.exists_polynomial_eval_length_le Polynomial.X
  have hL (a : α) : (g a).inputs + 1 + ((g a).inputs + 1) ≤ p.eval (enc a).length := by
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hp a
  let V : ExplicitCoinVerifier enc :=
    ⟨p, fun q => twoRoundQuery (g q.1) q.2, isOraclePolyTimeOn_twoRoundQuery hg⟩
  have hplen : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  let S : α → ProbComp VerifierView :=
    fun a => (fun r => simViewOn (g a) r) <$> BitString.sampleList (p.eval (enc a).length)
  have hsim (a : α) (ha : a ∈ X.yes) :
      CloseTo (ProbComp.eval (S a)) (V.view a (g a).best)
        ((1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4)) := by
    have hd := (hpol (f a) (K a)).1 (mem_yes_statisticalDifference.mp (hyes ha))
    rw [show ProbComp.eval (S a) = (BitString.uniformList _).map (simViewOn (g a)) by
      rw [ProbComp.eval_map, BitString.eval_sampleList]]
    refine (closeTo_simViewOn (g a) (hL a)).mono ?_
    rw [← ofReal_half_pow]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨V, fun a => (g a).best, S,
    IsPPTOn.of_seeded hplen (computableInPolyTime_simViewOn hg),
    fun a ha => ?_, fun a ha P' => ?_, hsim⟩
  · have hcl := ((hsim a ha).map VerifierView.accepted) {true}
    have hSacc : (ProbComp.eval (S a)).map VerifierView.accepted = PMF.pure true := by
      simp only [S, ProbComp.eval_map, PMF.map_comp]
      exact PMF.map_const _ true
    rw [hSacc, V.map_accepted_view, PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_self] at hcl
    exact tsub_le_iff_right.mpr hcl
  · have hd := (hpol (f a) (K a)).2
      ((mem_no_statisticalDifference (by norm_num : (1 / 3 : ℝ) < 2 / 3)).mp (hno ha))
    have hd16 : (g a).distance ≤ 1 / 16 := hd.trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 4 _)).trans (by norm_num))
    rw [ExplicitCoinVerifier.toIP, acceptProb_twoRoundQuery (g a) (hL a)]
    refine (acceptProb_sequentialRepeat_le (ε := 17 / 32) (fun Q => ?_) 2 P').trans ?_
    · refine ((g a).round_probability_le Q).trans ?_
      ennreal_to_real
      linarith [ENNReal.toReal_ofReal (g a).distance_nonneg]
    · ennreal_to_real
      norm_num

/-- **`PromiseReducibleToSD ⊆ PromiseHVSZK`**: every promise problem polynomial-time many-one
reducible to `StatisticalDifference (2 / 3) (1 / 3)` (including via length-shrinking reductions)
admits an honest-verifier statistical zero-knowledge interactive proof. -/
theorem PromiseReducibleToSD_subset_PromiseHVSZK {α : Type} (enc : α ↪ List Bool) :
    PromiseReducibleToSD enc ⊆ PromiseHVSZK enc := by
  intro X hX
  obtain ⟨V, P, S, hS, hc, hs, hsim⟩ := exists_hvszkProtocol_of_mem_PromiseReducibleToSD hX
  refine ⟨V, P, fun a ha => le_trans ?_ (hc a ha), hs, S,
    fun n => (1 / 2 : ℝ≥0) ^ (n + 4), hS,
    (Crypto.negligible_geometric (by norm_num)).shift 4, fun a ha => ?_⟩
  · have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
      ennreal_to_real
      norm_num
    have hle : (1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4) ≤ (1 / 2 : ℝ≥0∞) ^ 4 :=
      pow_le_pow_of_le_one zero_le hhalf (Nat.le_add_left 4 _)
    refine le_trans ?_ (tsub_le_tsub_left hle 1)
    ennreal_to_real
    norm_num
  · refine (hsim a ha).mono (le_of_eq ?_)
    push_cast
    rfl

/-- **`ReducibleToSD ⊆ HVSZK`**: specializing `PromiseReducibleToSD_subset_PromiseHVSZK` to total
languages. -/
theorem reducibleToSD_subset_HVSZK {α : Type} (enc : α ↪ List Bool) :
    ReducibleToSD enc ⊆ HVSZK enc :=
  fun _ hA => PromiseReducibleToSD_subset_PromiseHVSZK enc hA

/-- `StatisticalDifference α β` lies in `PromiseHVSZK encSDInstance` for all constant thresholds
`0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`. -/
theorem statisticalDifference_mem_PromiseHVSZK_of_lt_sq {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    StatisticalDifference α β ∈ PromiseHVSZK encSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encSDInstance
    (StatisticalDifference.polyTimeReducible hβ hβα hα hα1
      (by norm_num) (by norm_num) (by norm_num))

/-- **`StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK`**. -/
theorem statisticalDifference_mem_PromiseHVSZK :
    StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK encSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encSDInstance (.refl _ _)

/-- `GeneralStatisticalDifference α β` lies in `PromiseHVSZK encGeneralSDInstance` for all constant
thresholds `0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`. -/
theorem generalStatisticalDifference_mem_PromiseHVSZK {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    GeneralStatisticalDifference α β ∈ PromiseHVSZK encGeneralSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encGeneralSDInstance
    (GeneralStatisticalDifference.mem_PromiseReducibleToSD hβ hβα hα hα1)

end Cslib.Complexity
