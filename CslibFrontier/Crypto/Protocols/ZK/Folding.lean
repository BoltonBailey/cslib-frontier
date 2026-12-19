/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Generic Public-Coin Folding Schemes and Accumulator Folding

Defines a lightweight, self-contained interface for public-coin two-to-one folding schemes
(`FoldingScheme`) together with completeness (`FoldingComplete`), `k`-special soundness
(`FoldingKSpecialSoundness`), interactive folding soundness in `ℝ≥0` via
`Cslib.Crypto.Game.succProbability` (`soundnessGame`, `FoldingSoundness`), and iterated `N`-step
accumulator folding (`accumFold`, `accumProverTranscript`, `accumVerifierFold`,
`accumVerifierAccepts`), motivated by Nova ([KothapalliSettyTzialla2022], locator not verified)
and accumulation ([Valiant2008], locator not verified).

## Scope

This module formalizes:

1. **Core structures**: `FoldedPair`, `WitnessPair`, `CommitState`, `FoldingCheatingProver`, and
   `FoldingScheme`, parameterized over arbitrary universe-polymorphic instance, witness, message,
   challenge, and prover-randomness types with zero heavy leaf dependencies.
2. **Completeness and `k`-special soundness to soundness**:
   `FoldingScheme.kSpecialSoundness_implies_soundness` proves that deterministic `k`-forking
   extraction over a finite uniform challenge space `Chal` implies `FoldingSoundness` with error
   `(k - 1) / |Chal|` in `ℝ≥0`.
3. **Iterated `N`-step accumulator folding**: `FoldingScheme.accumFold_inst_eq_verifierFold` proves
   exact replay equivalence between prover accumulation and verifier-only transcript folding, and
   `FoldingScheme.accumFold_invariant` proves that `FoldingComplete` preserves relation
   satisfiability and verifier acceptance across any finite list of valid steps.

Model boundaries and out-of-scope items:

* The iterated accumulation layer models generic `N`-step accumulator folding over lists of
  satisfying steps; it does **not** formalize state-transition chaining `z_{i+1} = F(z_i)`,
  recursive verifier arithmetization, cycle-of-curves instantiation, IVC knowledge soundness,
  Fiat–Shamir ROM compilation, or zero-knowledge blinding.
* `[KothapalliSettyTzialla2022]` and `[Valiant2008]` are cited from bibliographic metadata only
  (locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.ZK.FoldedPair`, `Cslib.Crypto.Protocols.ZK.WitnessPair`,
  `Cslib.Crypto.Protocols.ZK.CommitState`, `Cslib.Crypto.Protocols.ZK.FoldingCheatingProver`:
  structured message, response, and cheating-prover records for folding games.
* `Cslib.Crypto.Protocols.ZK.FoldingScheme`: generic public-coin two-to-one folding scheme.
* `Cslib.Crypto.Protocols.ZK.FoldingScheme.FoldingComplete`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.FoldingKSpecialSoundness`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.soundnessGame`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.FoldingSoundness`: completeness, `k`-special soundness,
  and interactive soundness game/predicate in `ℝ≥0`.
* `Cslib.Crypto.Protocols.ZK.Accumulator`, `Cslib.Crypto.Protocols.ZK.AccumStep`,
  `Cslib.Crypto.Protocols.ZK.AccumVerifierStep`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumStep`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumFold`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumProverTranscript`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumVerifierFold`,
  `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumVerifierAccepts`: iterated `N`-step accumulator
  folding and verifier replay.

## Main results

* `Cslib.Crypto.Protocols.ZK.FoldingScheme.kSpecialSoundness_implies_soundness`: `k`-special
  soundness over uniform finite challenges implies folding soundness with error `(k - 1) / |Chal|`
  in `ℝ≥0`.
* `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumFold_inst_eq_verifierFold`: the accumulated
  instance produced by `accumFold` equals `accumVerifierFold` replayed on `accumProverTranscript`.
* `Cslib.Crypto.Protocols.ZK.FoldingScheme.accumFold_invariant`: under `FoldingComplete`, iterated
  accumulator folding preserves relation satisfiability and verifier acceptance.

## References

* [A. Kothapalli, S. Setty, I. Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding
  Schemes*][KothapalliSettyTzialla2022] (locator not verified).
* [P. Valiant, *Incrementally Verifiable Computation or Proofs of Knowledge Imply Time/Space
  Efficiency*][Valiant2008] (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

universe u₁ u₂ u₃ u₄ u₅

/-! ### Core folding-scheme structures -/

/-- Folded instance-witness pair output by the second stage of a cheating folding prover. -/
@[ext] structure FoldedPair (Inst : Type u₁) (Wit : Type u₂) where
  /-- Claimed folded instance. -/
  inst : Inst
  /-- Claimed witness for `inst`. -/
  wit : Wit

/-- Extracted pair of witnesses for two folded input instances `(U₁, U₂)`. -/
@[ext] structure WitnessPair (Wit : Type u₂) where
  /-- Extracted witness for the first input instance `U₁`. -/
  left : Wit
  /-- Extracted witness for the second input instance `U₂`. -/
  right : Wit

/-- First-stage cheating folding prover output pairing a public message with private state. -/
@[ext] structure CommitState (Msg : Type u₃) (State : Type u₅) where
  /-- Public folding message sent before seeing the verifier challenge. -/
  msg : Msg
  /-- Prover's private state carried into the response stage. -/
  state : State

/-- Two-stage adaptive cheating prover against a public-coin folding scheme. -/
structure FoldingCheatingProver (Inst : Type u₁) (Msg : Type u₃) (Chal : Type u₄)
    (Wit : Type u₂) where
  /-- Prover's private state type carried from commitment to response. -/
  State : Type (max u₁ u₂ u₃ u₄)
  /-- First stage: given `(U₁, U₂)`, sample a public folding message and internal state. -/
  commit : Inst → Inst → PMF (CommitState Msg State)
  /-- Second stage: given `(U₁, U₂)`, saved state, and challenge `c`, output a folded pair. -/
  respond : Inst → Inst → State → Chal → PMF (FoldedPair Inst Wit)

/-- Generic public-coin two-to-one folding scheme for relation `Rel : Inst → Wit → Prop`
([KothapalliSettyTzialla2022], locator not verified). -/
structure FoldingScheme (Inst : Type u₁) (Wit : Type u₂) (Msg : Type u₃) (Chal : Type u₄)
    (Rand : Type u₅) where
  /-- Underlying instance-witness relation preserved by folding. -/
  Rel : Inst → Wit → Prop
  /-- Honest prover's first-round folding message from `(U₁, U₂, W₁, W₂, rand)`. -/
  proverMsg : Inst → Inst → Wit → Wit → Rand → Msg
  /-- Verifier's deterministic folded instance computation from `(U₁, U₂, msg, c)`. -/
  foldInstance : Inst → Inst → Msg → Chal → Inst
  /-- Honest prover's folded witness computation from `(U₁, U₂, W₁, W₂, rand, c)`. -/
  foldWitness : Inst → Inst → Wit → Wit → Rand → Chal → Wit
  /-- Verifier's acceptance predicate on a folding transcript `(U₁, U₂, msg, c, U')`. -/
  foldVerify : Inst → Inst → Msg → Chal → Inst → Prop

/-- Running accumulator pairing an accumulated instance and its witness. -/
@[ext] structure Accumulator (Inst : Type u₁) (Wit : Type u₂) where
  /-- Running accumulated instance. -/
  inst : Inst
  /-- Witness satisfying `inst`. -/
  wit : Wit

/-- One prover step in iterated accumulator folding. -/
structure AccumStep (Inst : Type u₁) (Wit : Type u₂) (Chal : Type u₄) (Rand : Type u₅) where
  /-- Fresh step instance to fold into the running accumulator. -/
  inst : Inst
  /-- Witness satisfying `inst`. -/
  wit : Wit
  /-- Verifier folding challenge for this step. -/
  challenge : Chal
  /-- Prover folding randomness for this step. -/
  rand : Rand

/-- Verifier-visible transcript of one accumulator folding step. -/
structure AccumVerifierStep (Inst : Type u₁) (Msg : Type u₃) (Chal : Type u₄) where
  /-- Step instance folded into the running accumulator. -/
  inst : Inst
  /-- Public folding message sent by the prover. -/
  msg : Msg
  /-- Verifier folding challenge for this step. -/
  challenge : Chal

namespace FoldingScheme

variable {Inst : Type u₁} {Wit : Type u₂} {Msg : Type u₃} {Chal : Type u₄} {Rand : Type u₅}
  (F : FoldingScheme Inst Wit Msg Chal Rand)

/-! ### Security predicates, soundness game, and `k`-special soundness -/

/-- **Folding completeness**: folding any two satisfying instance-witness pairs `(U₁, W₁)` and
`(U₂, W₂)` passes `foldVerify` and produces a satisfying folded instance-witness pair for every
prover randomness `rand` and verifier challenge `c`. -/
def FoldingComplete : Prop :=
  ∀ U₁ U₂ W₁ W₂, F.Rel U₁ W₁ → F.Rel U₂ W₂ → ∀ (rand : Rand) (c : Chal),
    let msg := F.proverMsg U₁ U₂ W₁ W₂ rand
    let U' := F.foldInstance U₁ U₂ msg c
    let W' := F.foldWitness U₁ U₂ W₁ W₂ rand c
    F.foldVerify U₁ U₂ msg c U' ∧ F.Rel U' W'

/-- **`k`-special soundness for a folding scheme**: from `k` pairwise distinct challenges
`chals : Fin k → Chal` and `k` folded pairs `resps : Fin k → FoldedPair Inst Wit` sharing
prover message `msg` that each satisfy both `foldVerify` and `F.Rel`, `extract` recovers valid
witnesses `w.left` for `U₁` and `w.right` for `U₂`. -/
def FoldingKSpecialSoundness (k : ℕ)
    (extract : Inst → Inst → Msg → (Fin k → Chal) → (Fin k → FoldedPair Inst Wit) →
      WitnessPair Wit) : Prop :=
  ∀ U₁ U₂ msg (chals : Fin k → Chal) (resps : Fin k → FoldedPair Inst Wit),
    Function.Injective chals →
    (∀ i, F.foldVerify U₁ U₂ msg (chals i) (resps i).inst ∧ F.Rel (resps i).inst (resps i).wit) →
    F.Rel U₁ (extract U₁ U₂ msg chals resps).left ∧
      F.Rel U₂ (extract U₁ U₂ msg chals resps).right

open Classical in
/-- Interactive folding soundness game on `(U₁, U₂)` under uniform challenge `c ← Chal`: returns
`true` iff the cheating prover's folded pair passes both `foldVerify` and `F.Rel`. -/
noncomputable def soundnessGame [Fintype Chal] [Nonempty Chal]
    (A : FoldingCheatingProver Inst Msg Chal Wit) (U₁ U₂ : Inst) : Game :=
  (A.commit U₁ U₂).bind fun cs =>
    (PMF.uniformOfFintype Chal).bind fun c =>
      (A.respond U₁ U₂ cs.state c).map fun out =>
        decide (F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit)

/-- **Folding soundness** with error at most `ε : ℝ≥0`: whenever at least one of `(U₁, U₂)` is
unsatisfiable, every cheating prover wins `soundnessGame` with `Game.succProbability ≤ ε`. -/
def FoldingSoundness [Fintype Chal] [Nonempty Chal] (ε : ℝ≥0) : Prop :=
  ∀ (A : FoldingCheatingProver Inst Msg Chal Wit) (U₁ U₂ : Inst),
    (¬ (∃ w₁, F.Rel U₁ w₁) ∨ ¬ (∃ w₂, F.Rel U₂ w₂)) →
      Game.succProbability (F.soundnessGame A U₁ U₂) ≤ ε

/-- **`k`-special soundness implies folding soundness**: over any finite nonempty uniform challenge
space `Chal`, `k`-special soundness bounds the folding soundness error in `ℝ≥0` by
`(k - 1) / |Chal|` ([KothapalliSettyTzialla2022], locator not verified). -/
theorem kSpecialSoundness_implies_soundness [Fintype Chal] [Nonempty Chal]
    {F : FoldingScheme Inst Wit Msg Chal Rand} {k : ℕ}
    {extract : Inst → Inst → Msg → (Fin k → Chal) → (Fin k → FoldedPair Inst Wit) →
      WitnessPair Wit}
    (hss : F.FoldingKSpecialSoundness k extract) :
    F.FoldingSoundness (((k - 1 : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) := by
  classical
  intro A U₁ U₂ hunsat
  rw [← Game.advantage_pure_false, soundnessGame,
    ← PMF.bind_const (A.commit U₁ U₂) (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal (A.commit U₁ U₂) _ _ fun cs => ?_
  rw [Game.advantage_pure_false]
  let good : Set Chal :=
    {c | ∃ out : FoldedPair Inst Wit, F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit}
  have hcard : (Finset.univ.filter (· ∈ good)).card ≤ k - 1 := by
    by_contra hgt
    obtain ⟨t, ht, htcard⟩ :=
      Finset.exists_subset_card_eq (show k ≤ (Finset.univ.filter (· ∈ good)).card by omega)
    let e : t ≃ Fin k := Finset.equivFinOfCardEq htcard
    let chals : Fin k → Chal := fun i => (e.symm i).val
    have hinj : Function.Injective chals := fun i j hij => e.symm.injective (Subtype.ext hij)
    have hex : ∀ i, ∃ out : FoldedPair Inst Wit,
        F.foldVerify U₁ U₂ cs.msg (chals i) out.inst ∧ F.Rel out.inst out.wit := fun i =>
      (Finset.mem_filter.mp (ht (e.symm i).property)).2
    have ⟨h1, h2⟩ := hss U₁ U₂ cs.msg chals (fun i => Classical.choose (hex i)) hinj
      (fun i => Classical.choose_spec (hex i))
    exact hunsat.elim (fun hu => hu ⟨_, h1⟩) (fun hu => hu ⟨_, h2⟩)
  have hle : ((PMF.uniformOfFintype Chal).bind fun c => (A.respond U₁ U₂ cs.state c).map fun out =>
      decide (F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit)) true ≤
      ((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card Chal : ℝ≥0∞) := by
    calc ((PMF.uniformOfFintype Chal).bind fun c => (A.respond U₁ U₂ cs.state c).map fun out =>
            decide (F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit)) true
        ≤ (PMF.uniformOfFintype Chal).toOuterMeasure good := by
          rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun c => ?_
          by_cases hc : c ∈ good
          · rw [Set.indicator_of_mem hc]
            exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
          · rw [Set.indicator_of_notMem hc]
            have h0 : ((A.respond U₁ U₂ cs.state c).map fun out =>
                decide (F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit)) true =
                0 := by
              rw [PMF.map_apply, tsum_eq_zero_iff]
              intro out
              have hf : decide (F.foldVerify U₁ U₂ cs.msg c out.inst ∧ F.Rel out.inst out.wit) =
                  false := decide_eq_false fun h => hc ⟨out, h⟩
              simp only [hf, Bool.true_eq_false, ↓reduceIte]
            simp only [h0, mul_zero, le_rfl]
      _ = ((Finset.univ.filter (· ∈ good)).card : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
          Probability.PMF.toOuterMeasure_uniformOfFintype good
      _ ≤ ((k - 1 : ℕ) : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
      _ = ((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card Chal : ℝ≥0∞) := (div_eq_mul_inv _ _).symm
  ennreal_to_nnreal [Game.succProbability] using hle

/-! ### Iterated `N`-step accumulator folding -/

/-- Single accumulator folding step updating `(acc.inst, acc.wit)` with `st`. -/
def accumStep (acc : Accumulator Inst Wit) (st : AccumStep Inst Wit Chal Rand) :
    Accumulator Inst Wit :=
  let msg := F.proverMsg acc.inst st.inst acc.wit st.wit st.rand
  ⟨F.foldInstance acc.inst st.inst msg st.challenge,
   F.foldWitness acc.inst st.inst acc.wit st.wit st.rand st.challenge⟩

/-- Inductive `N`-step accumulator folding over a list of `N = steps.length` folding steps.
This captures generic accumulator folding completeness only (not state-transition chaining
`z_{i+1} = F(z_i)`, recursive verifier arithmetization, or IVC knowledge soundness). -/
def accumFold (F : FoldingScheme Inst Wit Msg Chal Rand) :
    Accumulator Inst Wit → List (AccumStep Inst Wit Chal Rand) → Accumulator Inst Wit
  | acc, [] => acc
  | acc, st :: rest => F.accumFold (F.accumStep acc st) rest

/-- Base equation for `accumFold`. -/
@[simp, scoped grind =]
theorem accumFold_nil (acc : Accumulator Inst Wit) : F.accumFold acc [] = acc := rfl

/-- Step equation for `accumFold`. -/
@[simp, scoped grind =]
theorem accumFold_cons (acc : Accumulator Inst Wit) (st : AccumStep Inst Wit Chal Rand)
    (rest : List (AccumStep Inst Wit Chal Rand)) :
    F.accumFold acc (st :: rest) = F.accumFold (F.accumStep acc st) rest := rfl

/-- Extract the verifier-visible transcript produced during `N`-step accumulator folding. -/
def accumProverTranscript (F : FoldingScheme Inst Wit Msg Chal Rand) :
    Accumulator Inst Wit → List (AccumStep Inst Wit Chal Rand) →
      List (AccumVerifierStep Inst Msg Chal)
  | _, [] => []
  | acc, st :: rest =>
    let msg := F.proverMsg acc.inst st.inst acc.wit st.wit st.rand
    ⟨st.inst, msg, st.challenge⟩ :: F.accumProverTranscript (F.accumStep acc st) rest

/-- Base equation for `accumProverTranscript`. -/
@[simp, scoped grind =]
theorem accumProverTranscript_nil (acc : Accumulator Inst Wit) :
    F.accumProverTranscript acc [] = [] := rfl

/-- Step equation for `accumProverTranscript`. -/
@[simp, scoped grind =]
theorem accumProverTranscript_cons (acc : Accumulator Inst Wit)
    (st : AccumStep Inst Wit Chal Rand) (rest : List (AccumStep Inst Wit Chal Rand)) :
    F.accumProverTranscript acc (st :: rest) =
      ⟨st.inst, F.proverMsg acc.inst st.inst acc.wit st.wit st.rand, st.challenge⟩ ::
        F.accumProverTranscript (F.accumStep acc st) rest := rfl

/-- Verifier-only `N`-step accumulator replay over a verifier transcript list. -/
def accumVerifierFold (F : FoldingScheme Inst Wit Msg Chal Rand) :
    Inst → List (AccumVerifierStep Inst Msg Chal) → Inst
  | U_acc, [] => U_acc
  | U_acc, vt :: rest =>
    F.accumVerifierFold (F.foldInstance U_acc vt.inst vt.msg vt.challenge) rest

/-- Base equation for `accumVerifierFold`. -/
@[simp, scoped grind =]
theorem accumVerifierFold_nil (U_acc : Inst) : F.accumVerifierFold U_acc [] = U_acc := rfl

/-- Step equation for `accumVerifierFold`. -/
@[simp, scoped grind =]
theorem accumVerifierFold_cons (U_acc : Inst) (vt : AccumVerifierStep Inst Msg Chal)
    (rest : List (AccumVerifierStep Inst Msg Chal)) :
    F.accumVerifierFold U_acc (vt :: rest) =
      F.accumVerifierFold (F.foldInstance U_acc vt.inst vt.msg vt.challenge) rest := rfl

/-- Verifier-only step-by-step acceptance predicate across an `N`-step accumulator transcript. -/
def accumVerifierAccepts (F : FoldingScheme Inst Wit Msg Chal Rand) :
    Inst → List (AccumVerifierStep Inst Msg Chal) → Prop
  | _, [] => True
  | U_acc, vt :: rest =>
    let U_next := F.foldInstance U_acc vt.inst vt.msg vt.challenge
    F.foldVerify U_acc vt.inst vt.msg vt.challenge U_next ∧ F.accumVerifierAccepts U_next rest

/-- Base equation for `accumVerifierAccepts`. -/
@[simp, scoped grind =]
theorem accumVerifierAccepts_nil (U_acc : Inst) : F.accumVerifierAccepts U_acc [] ↔ True := Iff.rfl

/-- Step equation for `accumVerifierAccepts`. -/
@[simp, scoped grind =]
theorem accumVerifierAccepts_cons (U_acc : Inst) (vt : AccumVerifierStep Inst Msg Chal)
    (rest : List (AccumVerifierStep Inst Msg Chal)) :
    F.accumVerifierAccepts U_acc (vt :: rest) ↔
      let U_next := F.foldInstance U_acc vt.inst vt.msg vt.challenge
      F.foldVerify U_acc vt.inst vt.msg vt.challenge U_next ∧
        F.accumVerifierAccepts U_next rest := Iff.rfl

/-- **Verifier transcript replay equivalence**: the final accumulated instance computed by
`accumFold` equals `accumVerifierFold` replayed over `accumProverTranscript`
([KothapalliSettyTzialla2022]; [Valiant2008], locators not verified). -/
theorem accumFold_inst_eq_verifierFold (acc : Accumulator Inst Wit)
    (steps : List (AccumStep Inst Wit Chal Rand)) :
    (F.accumFold acc steps).inst =
      F.accumVerifierFold acc.inst (F.accumProverTranscript acc steps) := by
  induction steps generalizing acc with
  | nil => simp only [accumFold_nil, accumProverTranscript_nil, accumVerifierFold_nil]
  | cons st rest ih =>
    simpa only [accumFold_cons, accumProverTranscript_cons, accumVerifierFold_cons, accumStep]
      using ih (F.accumStep acc st)

/-- **Iterated `N`-step accumulator-folding invariant**: under `FoldingComplete`, starting from any
satisfying accumulator `acc` and folding any list of `N = steps.length` satisfying steps preserves
exact relation satisfiability and verifier transcript acceptance (generic accumulator folding only;
state-transition linkage `z_{i+1} = F(z_i)` and IVC knowledge soundness are outside this layer;
[KothapalliSettyTzialla2022]; [Valiant2008], locators not verified). -/
theorem accumFold_invariant {F : FoldingScheme Inst Wit Msg Chal Rand}
    (hcomp : F.FoldingComplete) (acc : Accumulator Inst Wit)
    (steps : List (AccumStep Inst Wit Chal Rand))
    (hacc : F.Rel acc.inst acc.wit) (hsteps : ∀ st ∈ steps, F.Rel st.inst st.wit) :
    F.Rel (F.accumFold acc steps).inst (F.accumFold acc steps).wit ∧
      F.accumVerifierAccepts acc.inst (F.accumProverTranscript acc steps) := by
  induction steps generalizing acc with
  | nil =>
    simp only [accumFold_nil, accumProverTranscript_nil, accumVerifierAccepts_nil]
    exact ⟨hacc, trivial⟩
  | cons st rest ih =>
    have hst := hsteps st List.mem_cons_self
    have ⟨hver, hrel⟩ := hcomp acc.inst st.inst acc.wit st.wit hacc hst st.rand st.challenge
    have ⟨hrel_end, hver_end⟩ := ih (F.accumStep acc st) hrel
      (fun s hs => hsteps s (List.mem_cons_of_mem st hs))
    refine ⟨hrel_end, ?_⟩
    simp only [accumProverTranscript_cons, accumVerifierAccepts_cons, accumStep]
    exact ⟨hver, hver_end⟩

end FoldingScheme

-- Non-vacuity and soundness-boundary check: a 2-special-sound Boolean-conjunction folding scheme
-- over `Fin 5` satisfies completeness, `FoldingSoundness (1 / 5)`, and has an unsatisfiable
-- instance `false`, while skipping `foldVerify` violates `FoldingSoundness ε` for every `ε < 1`.
private example {ε : ℝ≥0} (hε : ε < 1) :
    let F : FoldingScheme Bool Unit Unit (Fin 5) Unit :=
      { Rel := fun b _ => b = true
        proverMsg := fun _ _ _ _ _ => ()
        foldInstance := fun b₁ b₂ _ _ => b₁ && b₂
        foldWitness := fun _ _ _ _ _ _ => ()
        foldVerify := fun b₁ b₂ _ _ b' => b' = (b₁ && b₂) }
    let F_bad : FoldingScheme Bool Unit Unit (Fin 5) Unit :=
      { F with foldVerify := fun _ _ _ _ _ => True }
    F.FoldingComplete ∧ F.FoldingSoundness ((1 : ℝ≥0) / 5) ∧ (¬ ∃ w, F.Rel false w) ∧
      ¬ F_bad.FoldingSoundness ε := by
  intro F F_bad
  have hcomp : F.FoldingComplete := by
    intro b₁ b₂ _ _ h1 h2 _ _
    simp only [F, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨trivial, h1, h2⟩
  have hss : F.FoldingKSpecialSoundness 2 (fun _ _ _ _ _ => ⟨(), ()⟩) := by
    intro b₁ b₂ _ _ resps _ hacc
    have ⟨hv, hr⟩ := hacc 0
    simp only [F] at hv hr ⊢
    rw [hv, Bool.and_eq_true] at hr
    exact hr
  refine ⟨hcomp, by simpa using FoldingScheme.kSpecialSoundness_implies_soundness hss,
    fun ⟨_, h⟩ => Bool.false_ne_true h, fun hs => ?_⟩
  let A : FoldingCheatingProver Bool Unit (Fin 5) Unit :=
    ⟨Unit, fun _ _ => PMF.pure ⟨(), ()⟩, fun _ _ _ _ => PMF.pure ⟨true, ()⟩⟩
  have hwin : F_bad.soundnessGame A true false = PMF.pure true := by
    simp only [FoldingScheme.soundnessGame, F_bad, F, A, PMF.pure_map, PMF.bind_const, and_self,
      decide_true]
  have hle := hs A true false (Or.inr fun ⟨_, h⟩ => Bool.false_ne_true h)
  rw [hwin, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_le_of_gt hε hle

end Cslib.Crypto.Protocols.ZK
