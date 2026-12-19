/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic

import CslibFrontier.Computability.Interactive.Sequential

/-!
# Round-0 Prover Oracle Wrapper and Straight-Line RBR Knowledge Extraction

This lightweight module provides a generic Round-0 prover-oracle wrapper for interactive oracle
proofs (IOPs) in `Cslib.Interactive`: a prover commits to a Round-0 oracle message `msg : M`
behind an `OracleInterface M` (for example a multilinear polynomial table), runs a body reduction
whose verifier does not depend on `msg`, and the wrapped verifier finishes by evaluating a Boolean
oracle check `check` against the Round-0 oracle.

Because the verifier's final decision queries `msg` only through `I : OracleInterface M` while
the full PIOP transcript records `msg` in Round 0, round-by-round soundness of the body verifier
lifts immediately to straight-line round-by-round knowledge soundness
(`withProverOracle_rbrKnowledgeSound`).

## Main definitions

* `Cslib.Interactive.answerProverOracle`: `Id`-valued oracle answer handler for a Round-0 oracle
  message `msg : M` followed by a body transcript `τ` (with single-query unfolding
  `Cslib.Interactive.interpret_answerProverOracle_query`).
* `Cslib.Interactive.queryOracleFin`: executes a finite vector of `k` uniform-response queries
  against a Round-0 prover oracle.
* `Cslib.Interactive.withProverOracleVerifier`: lifts a witness-independent body verifier behind
  a Round-0 prover oracle `I` and final Boolean oracle check `check` (with samplers equality
  `Cslib.Interactive.withProverOracleVerifier_samplers`).
* `Cslib.Interactive.withProverOracle`: wraps a prover-oracle-parameterized body reduction behind
  a Round-0 honest oracle message `honestMsg` (with verifier equality
  `Cslib.Interactive.withProverOracle_verifier_eq`).

## Main results

* `Cslib.Interactive.interpret_queryOracleFin`: interpreting `queryOracleFin` evaluates
  `I.answer msg` pointwise.
* `Cslib.Interactive.outputOn_withProverOracleVerifier`: exact output characterization of
  `withProverOracleVerifier`.
* `Cslib.Interactive.withProverOracle_complete`: perfect completeness lifted from the body
  reduction and oracle check.
* `Cslib.Interactive.withProverOracle_rbrKnowledgeSound`: straight-line round-by-round knowledge
  soundness lifted from body round-by-round soundness and oracle check soundness.
-/

public section

namespace Cslib.Interactive

open Cslib.Interactive.Spec
open scoped ENNReal

variable {M : Type} (I : OracleInterface M) {bodySpec : Spec}
  {Stmt BodyStmt WitIn BodyOut WitOut : Type}

/-- Answer handler for a Round-0 oracle message `msg : M` followed by a body transcript `τ`. -/
def answerProverOracle (msg : M) (τ : Transcript bodySpec) :
    (q : Empty ⊕ MsgQuery (.prover M I :: bodySpec)) →
      (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) q :=
  OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
    (Transcript.answer (.prover M I :: bodySpec) (msg, τ))

/-- Evaluating a single Round-0 oracle query under `answerProverOracle` returns `I.answer msg q`. -/
theorem interpret_answerProverOracle_query (msg : M) (τ : Transcript bodySpec) (q : I.Query) :
    OracleComp.interpret (m := Id) (answerProverOracle I msg τ)
      (OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inr (.inl q))) =
      I.answer msg q := by
  rfl

private def liftOracleBodyDecision {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inl q))
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inr (.inr q))))
    p

private theorem interpret_liftOracleBodyDecision {α : Type} (msg : M) (τ : Transcript bodySpec)
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (liftOracleBodyDecision I p) =
      OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer bodySpec τ))
        p := by
  refine (OracleComp.interpret_interpret (m := Id) _ _ _).trans ?_
  refine congrArg (OracleComp.interpret · p) (funext fun q => ?_)
  rcases q with e | _
  · exact e.elim
  · rfl

/-- Query a finite vector of `k` queries against a uniform-response Round-0 prover oracle `I`. -/
def queryOracleFin {Resp : Type} (hresp : ∀ q : I.Query, I.Response q = Resp) :
    (k : ℕ) → (Fin k → I.Query) →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (Fin k → Resp)
  | 0, _ => pure Fin.elim0
  | k + 1, qs => do
    let headRaw ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inr (.inl (qs 0)))
    let head : Resp := cast (hresp (qs 0)) headRaw
    let tail ← queryOracleFin hresp k (fun i => qs i.succ)
    return Fin.cons head tail

/-- Interpreting `queryOracleFin` under `answerProverOracle` evaluates `I.answer msg` pointwise. -/
theorem interpret_queryOracleFin {Resp : Type} (hresp : ∀ q : I.Query, I.Response q = Resp)
    (msg : M) (τ : Transcript bodySpec) :
    ∀ (k : ℕ) (qs : Fin k → I.Query),
      OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (queryOracleFin I hresp k qs) =
        fun i => cast (hresp (qs i)) (I.answer msg (qs i))
  | 0, _ => by
    funext i
    exact i.elim0
  | k + 1, qs => by
    simp only [queryOracleFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, interpret_queryOracleFin hresp msg τ k]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Verifier wrapping a body verifier `bodyV` behind a Round-0 prover oracle `I`, statement map
`liftStmt`, and final Boolean oracle check `check`. -/
def withProverOracleVerifier
    (liftStmt : Stmt → BodyStmt)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    Verifier OracleSpec.empty (.prover M I :: bodySpec) Stmt Unit where
  samplers := bodyV.samplers
  decide x c := do
    match ← liftOracleBodyDecision I (bodyV.decide (liftStmt x) c) with
    | none => return none
    | some out =>
      let ok ← check out
      return if ok = true then some () else none

/-- Challenge samplers of `withProverOracleVerifier` are identically `bodyV.samplers`. -/
@[simp] theorem withProverOracleVerifier_samplers
    (liftStmt : Stmt → BodyStmt)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    (withProverOracleVerifier I liftStmt bodyV check).samplers = bodyV.samplers := by
  rfl

/-- Output characterization of `withProverOracleVerifier`. -/
theorem outputOn_withProverOracleVerifier
    (liftStmt : Stmt → BodyStmt)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (x : Stmt) (msg : M) (τ : Transcript bodySpec) :
    (withProverOracleVerifier I liftStmt bodyV check).outputOn x (msg, τ) =
      match bodyV.outputOn (liftStmt x) τ with
      | none => none
      | some out =>
        if (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true
          then some () else none := by
  change OracleComp.interpret (m := Id) (answerProverOracle I msg τ)
      ((withProverOracleVerifier I liftStmt bodyV check).decide x _) = _
  simp only [withProverOracleVerifier]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  rw [interpret_liftOracleBodyDecision]
  change OracleComp.interpret (m := Id) (answerProverOracle I msg τ)
      (match bodyV.outputOn (liftStmt x) τ with
        | none => pure none
        | some out => do
          let ok ← check out
          pure (if ok = true then some () else none)) = _
  cases bodyV.outputOn (liftStmt x) τ with
  | none => rfl
  | some out =>
    exact (OracleComp.interpret_bind (m := Id) _ _ _).trans rfl

/-- Reduction wrapping a prover-oracle-parameterized body reduction `bodyR` behind a Round-0 oracle
message computed by `honestMsg`. -/
def withProverOracle
    (honestMsg : Stmt → WitIn → M) (liftStmt : Stmt → BodyStmt)
    (bodyR : M → Reduction OracleSpec.empty OracleSpec.empty bodySpec BodyStmt Unit BodyOut WitOut)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    Reduction OracleSpec.empty OracleSpec.empty (.prover M I :: bodySpec) Stmt WitIn Unit Unit where
  prover x w :=
    let msg := honestMsg x w
    pure (show ProbOracleComp OracleSpec.empty
        (M × ProverStrategy (ProbOracleComp OracleSpec.empty) bodySpec (Unit × Unit)) from do
      let st ← (bodyR msg).prover (liftStmt x) ()
      let st' ← ProverStrategy.bindLeaf bodySpec st fun _ _ => pure ((), ())
      return (msg, st'))
  verifier := withProverOracleVerifier I liftStmt bodyV check

/-- The verifier of `withProverOracle` is identically `withProverOracleVerifier`. -/
theorem withProverOracle_verifier_eq
    (honestMsg : Stmt → WitIn → M) (liftStmt : Stmt → BodyStmt)
    (bodyR : M → Reduction OracleSpec.empty OracleSpec.empty bodySpec BodyStmt Unit BodyOut WitOut)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    (withProverOracle I honestMsg liftStmt bodyR bodyV check).verifier =
      withProverOracleVerifier I liftStmt bodyV check := by
  rfl

/-- Perfect completeness of `withProverOracle` given body completeness and check completeness. -/
theorem withProverOracle_complete
    (honestMsg : Stmt → WitIn → M) (liftStmt : Stmt → BodyStmt)
    (bodyR : M → Reduction OracleSpec.empty OracleSpec.empty bodySpec BodyStmt Unit BodyOut WitOut)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (hV : ∀ msg, (bodyR msg).verifier = bodyV)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (rel : Stmt → WitIn → Prop) (bodyRel : M → BodyStmt → Prop) (target : M → BodyOut → Prop)
    (hHonest : ∀ x w, rel x w → bodyRel (honestMsg x w) (liftStmt x))
    (hCheck : ∀ msg τ out, target msg out →
      (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true)
    (hComp : ∀ msg, (bodyR msg).Complete World.plain (fun x _ => bodyRel msg x)
      (fun out _ => target msg out) 0) :
    (withProverOracle I honestMsg liftStmt bodyR bodyV check).Complete
      World.plain rel Accept 0 := by
  intro x w hxw
  let msg := honestMsg x w
  have hlaw :
      plainLaw ((withProverOracle I honestMsg liftStmt bodyR bodyV check).prover x w >>=
          runStrategy (.prover M I :: bodySpec) bodyV.samplers) =
        (plainLaw ((bodyR msg).prover (liftStmt x) () >>=
            runStrategy bodySpec (bodyR msg).verifier.samplers)).map
          fun r => ((msg, r.1), ((), ())) := by
    rw [hV msg]
    simp only [withProverOracle, msg, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map_bind]
    congr 1
    funext st
    rw [← PMF.bind_bind, ← plainLaw_bind, plainLaw_bindLeaf_pure_run]
    simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    rfl
  have hbody := hComp msg (liftStmt x) () (hHonest x w hxw)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hbody ⊢
  change (plainLaw ((withProverOracle I honestMsg liftStmt bodyR bodyV check).prover x w >>=
      runStrategy _ bodyV.samplers)).toOuterMeasure _ ≤ 0
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) hbody
  rintro ⟨τ, out, _⟩ hr ⟨hout, htgt⟩
  dsimp only at hout htgt
  rw [hV msg] at hout
  apply hr
  refine ⟨?_, trivial⟩
  change (withProverOracleVerifier I liftStmt bodyV check).outputOn x (msg, τ) = some ()
  rw [outputOn_withProverOracleVerifier, hout]
  exact ite_eq_left (hCheck msg τ out htgt)

/-- Straight-line round-by-round knowledge soundness of `withProverOracleVerifier` with extractor
`fun _ τ _ => extract τ.1`. -/
theorem withProverOracle_rbrKnowledgeSound
    (liftStmt : Stmt → BodyStmt)
    (bodyV : Verifier OracleSpec.empty bodySpec BodyStmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (rel : Stmt → WitIn → Prop) (bodyRel : M → BodyStmt → Prop) (target : M → BodyOut → Prop)
    (extract : M → WitIn)
    (hExtract : ∀ msg x, bodyRel msg (liftStmt x) → rel x (extract msg))
    (hCheckSound : ∀ msg τ out,
      (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true →
      target msg out)
    {ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec}
    (hRbr : ∀ msg, bodyV.RbrSound {x | bodyRel msg x} {out | target msg out} ε) :
    (withProverOracleVerifier I liftStmt bodyV check).RbrKnowledgeSound rel Accept
      (fun _ τ _ => extract τ.1) ε := by
  choose S hinit hround using hRbr
  unfold Verifier.RbrKnowledgeSound
  refine ⟨fun x p => match p with
      | none => False
      | some (msg, pb) => ¬ bodyRel msg (liftStmt x) ∧ S msg (liftStmt x) pb,
    fun _ => not_false,
    fun x => ⟨fun _ msg ⟨hnrel, hS⟩ => hinit msg (liftStmt x) hnrel hS, fun msg => ?_⟩⟩
  by_cases hrel : bodyRel msg (liftStmt x)
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun τ => ?_)
      (rbrFrom_false bodySpec bodyV.samplers ε)
    exact ⟨False.elim, fun ⟨_, _, _, _, hnot⟩ => hnot (hExtract msg x hrel)⟩
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun _ => Iff.rfl)
      (RbrFrom.mono_wins ?_ (hround msg (liftStmt x)))
    rintro τ ⟨_, _, hout, _, _⟩
    rw [outputOn_withProverOracleVerifier] at hout
    rcases hb : bodyV.outputOn (liftStmt x) τ with _ | out <;> simp only [hb] at hout
    · cases hout
    · split_ifs at hout with hchk
      exact ⟨out, hCheckSound msg τ out hchk, rfl⟩

end Cslib.Interactive
