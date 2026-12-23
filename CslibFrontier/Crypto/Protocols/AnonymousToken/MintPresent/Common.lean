/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Inversion
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Shared Commit–Mint–Present combinators, extraction games, and opening inversion

Shared constructions and concrete reduction lemmas for Commit-and-Prove anonymous token
protocols (`ACT` and `IHAT`):

* `OpenedMsg` and `findBindingCollision` scan a transcript's opened commitments for a pair with
  distinct semantic messages and equal commitment digest, directly yielding a
  `Commitment.BindingCollision`.
* `multiExtractFailExperiment` and `simExtractFailExperiment` state multi-proof straight-line
  extraction failure and fresh-statement simulation-extractability failure for a
  `PresentationSystem` against an extractor-independent adversary.
* `blindComInvHidingAdv`, `blindComInvBindingAdv`, and
  `blindCom_inversion_le_hiding_add_binding` show that inverting a blind commitment opening
  `r ↦ C.eval m₀ r` reduces concretely to single-slot hiding plus commitment binding for any
  distinct message `m₁ ≠ m₀`.

All security statements here are concrete, finite-query reduction lemmas over `ProbComp` and
`ProbOracleComp` without running-time claims.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.sum`: disjoint sum of two
  `PresentationSystem`s sharing commitment opening handles.
* `Cslib.Crypto.AnonymousToken.MintPresent.SecretOpeningZKQuery`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKReply`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKExperiment`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKAdvantage`: multi-instance secret-opening
  zero-knowledge game with reusable opaque opening handles.
* `Cslib.Crypto.AnonymousToken.MintPresent.OpenedMsg`: committed message-and-opening record.
* `Cslib.Crypto.AnonymousToken.MintPresent.findBindingCollision`: computable message-level
  commitment collision finder.
* `Cslib.Crypto.AnonymousToken.MintPresent.multiExtractFailExperiment`: multi-proof straight-line
  extraction-failure experiment.
* `Cslib.Crypto.AnonymousToken.MintPresent.simExtractFailExperiment`: fresh-statement
  simulation-extractability failure experiment.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindComInvHidingAdv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.blindComInvBindingAdv`: explicit hiding and binding
  reductions from a blind-commitment opening inverter.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.sum_complete`: completeness of the
  disjoint sum of two complete presentation systems.
* `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKAdvantage_eq_zero_of_eval_eq`: equal
  prover and simulator distributions on valid `(stmt, wit)` yield zero secret-opening ZK advantage.
* `Cslib.Crypto.AnonymousToken.MintPresent.findBindingCollision_some`: every witness returned by
  `findBindingCollision` belongs to the input list with distinct messages opening to the same
  commitment.
* `Cslib.Crypto.AnonymousToken.MintPresent.findBindingCollision_eq_none_iff`: returning `none`
  characterizes message-binding on the listed openings.
* `multiExtractFailExperiment_succProbability_eq_zero_of_sound`,
  `simExtractFailExperiment_succProbability_eq_zero_of_sound`: a sound extractor in
  `Cslib.Crypto.AnonymousToken.MintPresent` has extraction-failure probability `0` in both
  extraction games.
* `Cslib.Crypto.AnonymousToken.MintPresent.blindCom_inversion_le_hiding_add_binding`: concrete
  reduction bounding blind-commitment opening inversion by hiding advantage plus binding-collision
  probability.

## References

Original modular combinators and concrete reduction lemmas built on
`CslibFrontier.Crypto.Computational.Commitment.Scheme` (following [BonehShoup2023], Section 8.12,
Definition 8.8) and `CslibFrontier.Crypto.Game.Inversion`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Disjoint sum of presentation systems and multi-instance secret-opening ZK -/

/-- Disjoint sum of two `PresentationSystem`s so issuance and presentation proofs sharing the same
hidden commitment opening handle `cid` are governed by a single `secretOpeningZKExperiment`. -/
@[expose] def PresentationSystem.sum {S₁ W₁ P₁ S₂ W₂ P₂ : Type}
    (A : PresentationSystem S₁ W₁ P₁) (B : PresentationSystem S₂ W₂ P₂) :
    PresentationSystem (S₁ ⊕ S₂) (W₁ ⊕ W₂) (P₁ ⊕ P₂) where
  rel
    | .inl s, .inl w => A.rel s w
    | .inr s, .inr w => B.rel s w
    | _, _ => False
  prove
    | .inl s, .inl w => Sum.inl <$> A.prove s w
    | .inr s, .inr w => Sum.inr <$> B.prove s w
    | .inl s, .inr _ => Sum.inl <$> A.simProve s
    | .inr s, .inl _ => Sum.inr <$> B.simProve s
  verify
    | .inl s, .inl p => A.verify s p
    | .inr s, .inr p => B.verify s p
    | _, _ => false
  simProve
    | .inl s => Sum.inl <$> A.simProve s
    | .inr s => Sum.inr <$> B.simProve s

/-- The disjoint sum of two complete `PresentationSystem`s is complete. -/
theorem PresentationSystem.sum_complete {S₁ W₁ P₁ S₂ W₂ P₂ : Type}
    {A : PresentationSystem S₁ W₁ P₁} {B : PresentationSystem S₂ W₂ P₂}
    (hA : A.Complete) (hB : B.Complete) : (A.sum B).Complete := by
  intro stmt wit hrel pf hpf
  cases stmt <;> cases wit
  · simp only [PresentationSystem.sum, ProbComp.eval_map, PMF.mem_support_map_iff] at hrel hpf
    obtain ⟨p, hp, rfl⟩ := hpf
    exact hA _ _ hrel p hp
  · exact hrel.elim
  · exact hrel.elim
  · simp only [PresentationSystem.sum, ProbComp.eval_map, PMF.mem_support_map_iff] at hrel hpf
    obtain ⟨p, hp, rfl⟩ := hpf
    exact hB _ _ hrel p hp

section SecretOpeningZK
variable {Msg Com Opening Stmt Wit AuxWit Proof : Type}

/-- Multi-instance secret-opening ZK queries with reusable opaque opening handles. -/
inductive SecretOpeningZKQuery (Msg Stmt AuxWit : Type) where
  /-- Sample hidden `r ← openSample`, store `(msg, r)`, return `(cid, Com(msg, r))`. -/
  | commit (msg : Msg)
  /-- Request a proof for `stmt` assembling the witness from `handles` and `aux`. -/
  | prove (handles : List ℕ) (stmt : Stmt) (aux : AuxWit)

/-- Oracle reply type for `SecretOpeningZKQuery`. -/
abbrev secretOpeningZKReply (Msg Com Stmt AuxWit Proof : Type) :
    SecretOpeningZKQuery Msg Stmt AuxWit → Type
  | .commit _ => ℕ × Com
  | .prove _ _ _ => Option Proof

variable (C : BlindCom Msg Com Opening) (P : PresentationSystem Stmt Wit Proof)
  (mkWit : List (Msg × Opening) → AuxWit → Option Wit)

/-- Idealized real (`useSim = false`) vs. simulated (`useSim = true`) secret-opening ZK oracle
(uses `Classical.propDecidable` to gate on abstract `P.rel`; game specification, not executable). -/
@[expose] noncomputable def secretOpeningZKOracle (useSim : Bool) :
    (q : SecretOpeningZKQuery Msg Stmt AuxWit) →
      StateT (List (Msg × Opening)) ProbComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof q)
  | .commit msg => fun st =>
    (fun r => ((st.length, C.eval msg r), st ++ [(msg, r)])) <$> C.openSample
  | .prove handles stmt aux => fun st =>
    match (handles.mapM fun cid => st[cid]?).bind (fun entries => mkWit entries aux) with
    | none => pure (none, st)
    | some wit =>
      open Classical in
      if P.rel stmt wit then
        (fun pf => (some pf, st)) <$> (if useSim then P.simProve stmt else P.prove stmt wit)
      else pure (none, st)

/-- Real (`useSim = false`) and simulated (`useSim = true`) secret-opening ZK experiments. -/
@[expose] noncomputable def secretOpeningZKExperiment
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) (useSim : Bool) :
    Experiment :=
  Prod.fst <$> ((D.runState (secretOpeningZKOracle C P mkWit useSim)).run [])

/-- Secret-opening multi-instance ZK distinguishing advantage of `D`. -/
noncomputable abbrev secretOpeningZKAdvantage
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) : ℝ≥0 :=
  Experiment.advantage (secretOpeningZKExperiment C P mkWit D false)
    (secretOpeningZKExperiment C P mkWit D true)

/-- Equal prover and simulator distributions on valid `(stmt, wit)` yield zero advantage. -/
theorem secretOpeningZKAdvantage_eq_zero_of_eval_eq
    (hsim : ∀ stmt wit, P.rel stmt wit → (P.prove stmt wit).eval = (P.simProve stmt).eval)
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) :
    secretOpeningZKAdvantage C P mkWit D = 0 := by
  have horacle : (fun q st => (secretOpeningZKOracle C P mkWit false q st).eval) =
      (fun q st => (secretOpeningZKOracle C P mkWit true q st).eval) := by
    funext q st
    cases q with
    | commit _ => rfl
    | prove handles stmt aux =>
      dsimp only [secretOpeningZKOracle]
      cases (handles.mapM fun cid => st[cid]?).bind (fun entries => mkWit entries aux) with
      | none => rfl
      | some wit =>
        by_cases hrel : P.rel stmt wit
        · simp only [Bool.false_eq_true, ↓reduceIte, hrel, ProbComp.eval_map, hsim stmt wit hrel]
        · simp only [hrel, ↓reduceIte]
  simp only [secretOpeningZKAdvantage, Experiment.advantage, secretOpeningZKExperiment,
    ProbComp.eval_map, ProbOracleComp.eval_runState, horacle, Game.advantage_self]

end SecretOpeningZK

/-! ### Message-level commitment binding search -/

/-- Message-and-opening record for commitment binding searches. -/
structure OpenedMsg (Msg Opening : Type) where
  /-- Committed semantic message. -/
  msg : Msg
  /-- Opening randomness used to commit `msg`. -/
  opening : Opening
  deriving DecidableEq

/-- Computable message-level commitment collision finder: returns the first pair with *distinct
messages* `a.msg ≠ b.msg` and equal commitment `eval a.msg a.opening = eval b.msg b.opening`.
Pairs with equal message and distinct openings are skipped, so every returned witness directly wins
`Commitment.Scheme.bindingExperiment`. -/
@[expose] def findBindingCollision {Msg Com Opening : Type} [DecidableEq Msg] [DecidableEq Com]
    (eval : Msg → Opening → Com) :
    List (OpenedMsg Msg Opening) → Option (Commitment.BindingCollision Msg Com Opening)
  | [] => none
  | x :: xs =>
    let cx := eval x.msg x.opening
    match xs.find? (fun y => decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = cx)) with
    | some y => some ⟨cx, x.msg, x.opening, y.msg, y.opening⟩
    | none => findBindingCollision eval xs

/-- Every witness returned by `findBindingCollision` comes from the input list and has distinct
messages opening to the same commitment. -/
theorem findBindingCollision_some {Msg Com Opening : Type} [DecidableEq Msg] [DecidableEq Com]
    {eval : Msg → Opening → Com} {xs : List (OpenedMsg Msg Opening)}
    {col : Commitment.BindingCollision Msg Com Opening}
    (h : findBindingCollision eval xs = some col) :
    (⟨col.msg₀, col.opening₀⟩ : OpenedMsg Msg Opening) ∈ xs ∧
    (⟨col.msg₁, col.opening₁⟩ : OpenedMsg Msg Opening) ∈ xs ∧
    col.msg₀ ≠ col.msg₁ ∧
    eval col.msg₀ col.opening₀ = col.commitment ∧
    eval col.msg₁ col.opening₁ = col.commitment := by
  induction xs with
  | nil => exact nomatch h
  | cons x xs ih =>
    cases hfind : xs.find? (fun y =>
        decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = eval x.msg x.opening)) with
    | some y =>
      simp only [findBindingCollision, hfind, Option.some.injEq] at h
      subst h
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem x (List.mem_of_find?_eq_some hfind),
        hpred.1, rfl, hpred.2⟩
    | none =>
      simp only [findBindingCollision, hfind] at h
      obtain ⟨h0, h1, hne, he0, he1⟩ := ih h
      exact ⟨List.mem_cons_of_mem x h0, List.mem_cons_of_mem x h1, hne, he0, he1⟩

/-- `findBindingCollision` returns `none` iff equal commitments in `xs` force equal messages. -/
theorem findBindingCollision_eq_none_iff {Msg Com Opening : Type}
    [DecidableEq Msg] [DecidableEq Com]
    {eval : Msg → Opening → Com} {xs : List (OpenedMsg Msg Opening)} :
    findBindingCollision eval xs = none ↔
      ∀ a ∈ xs, ∀ b ∈ xs, eval a.msg a.opening = eval b.msg b.opening → a.msg = b.msg := by
  constructor
  · induction xs with
    | nil => intro _ _ ha; exact (List.not_mem_nil ha).elim
    | cons x xs ih =>
      intro h a ha b hb heq
      cases hfind : xs.find? (fun y =>
          decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = eval x.msg x.opening)) with
      | some _ => simp only [findBindingCollision, hfind, reduceCtorEq] at h
      | none =>
        simp only [findBindingCollision, hfind] at h
        have hnone := List.find?_eq_none.mp hfind
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · by_contra hne
          exact hnone b hb' (decide_eq_true ⟨hne, heq.symm⟩)
        · by_contra hne
          exact hnone a ha' (decide_eq_true ⟨Ne.symm hne, heq⟩)
        · exact ih h a ha' b hb' heq
  · intro hbind
    cases h : findBindingCollision eval xs with
    | none => rfl
    | some col =>
      obtain ⟨h0, h1, hne, he0, he1⟩ := findBindingCollision_some h
      exact (hne (hbind ⟨col.msg₀, col.opening₀⟩ h0 ⟨col.msg₁, col.opening₁⟩ h1
        (he0.trans he1.symm))).elim

/-! ### Multi-proof and simulation-extractability failure experiments -/

/-- Multi-proof straight-line extraction-failure experiment for a `PresentationSystem`: runs an
extractor-independent adversary `B` returning a list of `(stmt, proof)` pairs and accepts iff at
least one pair passes `P.verify` while `extract` fails to return a valid witness for `P.rel`. -/
@[expose] noncomputable def multiExtractFailExperiment {Stmt Wit Proof : Type}
    (P : PresentationSystem Stmt Wit Proof)
    (extract : Stmt → Proof → Option Wit)
    (B : ProbComp (List (Stmt × Proof))) : Experiment :=
  open Classical in do
  let pairs ← B
  return pairs.any fun sp =>
    P.verify sp.1 sp.2 &&
      match extract sp.1 sp.2 with
      | none => true
      | some w => !decide (P.rel sp.1 w)

/-- Fresh-statement simulation-extractability failure experiment: gives an extractor-independent
adversary `B` oracle access to `P.simProve`, and accepts iff `B` returns `some (stmt, pf)` such
that `stmt` was never queried to `P.simProve`, `P.verify stmt pf = true`, and `extract stmt pf`
fails to produce a valid witness for `P.rel stmt`. -/
@[expose] noncomputable def simExtractFailExperiment {Stmt Wit Proof : Type} [DecidableEq Stmt]
    (P : PresentationSystem Stmt Wit Proof)
    (extract : Stmt → Proof → Option Wit)
    (B : ProbOracleComp (fun _ : Stmt => Proof) (Option (Stmt × Proof))) : Experiment :=
  open Classical in do
  let (out?, log) ← B.runLog P.simProve
  match out? with
  | none => return false
  | some sp =>
    return decide (sp.1 ∉ log.map Prod.fst) && P.verify sp.1 sp.2 &&
      match extract sp.1 sp.2 with
      | none => true
      | some w => !decide (P.rel sp.1 w)

private lemma extractFail_eq_false_of_sound {Stmt Wit Proof : Type}
    {P : PresentationSystem Stmt Wit Proof} {extract : Stmt → Proof → Option Wit}
    (hsound : ∀ s p, P.verify s p = true → ∃ w, extract s p = some w ∧ P.rel s w)
    (sp : Stmt × Proof) :
    (open Classical in P.verify sp.1 sp.2 &&
      match extract sp.1 sp.2 with | none => true | some w => !decide (P.rel sp.1 w)) =
      false := by
  cases hv : P.verify sp.1 sp.2 with
  | false => rfl
  | true =>
    obtain ⟨w, hext, hrel⟩ := hsound sp.1 sp.2 hv
    simp only [hext, hrel, decide_true, Bool.not_true, Bool.and_false]

/-- If `extract` recovers a valid witness for every verifying `(stmt, proof)` pair, then
`multiExtractFailExperiment` has success probability `0`. -/
theorem multiExtractFailExperiment_succProbability_eq_zero_of_sound {Stmt Wit Proof : Type}
    (P : PresentationSystem Stmt Wit Proof)
    (extract : Stmt → Proof → Option Wit)
    (hsound : ∀ s p, P.verify s p = true → ∃ w, extract s p = some w ∧ P.rel s w)
    (B : ProbComp (List (Stmt × Proof))) :
    (multiExtractFailExperiment P extract B).succProbability = 0 := by
  have hany (pairs : List (Stmt × Proof)) :
      (open Classical in pairs.any fun sp =>
        P.verify sp.1 sp.2 &&
          match extract sp.1 sp.2 with | none => true | some w => !decide (P.rel sp.1 w)) =
        false :=
    List.any_eq_false.mpr fun sp _ => by
      simp only [extractFail_eq_false_of_sound hsound sp, Bool.false_eq_true, not_false_eq_true]
  have heval : (multiExtractFailExperiment P extract B).eval = PMF.pure false := by
    simp only [multiExtractFailExperiment, ProbComp.eval_bind, ProbComp.eval_pure, hany,
      PMF.bind_const]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- If `extract` recovers a valid witness for every verifying `(stmt, proof)` pair, then
`simExtractFailExperiment` has success probability `0`. -/
theorem simExtractFailExperiment_succProbability_eq_zero_of_sound {Stmt Wit Proof : Type}
    [DecidableEq Stmt] (P : PresentationSystem Stmt Wit Proof)
    (extract : Stmt → Proof → Option Wit)
    (hsound : ∀ s p, P.verify s p = true → ∃ w, extract s p = some w ∧ P.rel s w)
    (B : ProbOracleComp (fun _ : Stmt => Proof) (Option (Stmt × Proof))) :
    (simExtractFailExperiment P extract B).succProbability = 0 := by
  have hstep (r : Option (Stmt × Proof) × List (Stmt × Proof)) :
      (open Classical in match r.1 with
        | none => pure false
        | some sp => pure (decide (sp.1 ∉ r.2.map Prod.fst) && P.verify sp.1 sp.2 &&
            match extract sp.1 sp.2 with
            | none => true
            | some w => !decide (P.rel sp.1 w)) : ProbComp Bool).eval =
        PMF.pure false := by
    rcases r with ⟨none | sp, log⟩
    · exact ProbComp.eval_pure false
    · simp only [Bool.and_assoc, extractFail_eq_false_of_sound hsound sp, Bool.and_false,
        ProbComp.eval_pure]
  have heval : (simExtractFailExperiment P extract B).eval = PMF.pure false := by
    simp only [simExtractFailExperiment, ProbComp.eval_bind, hstep, PMF.bind_const]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-! ### Opening inversion from commitment hiding and binding -/

/-- Explicit `Unit`-state hiding reduction from an opening inverter `I` on `C.eval m₀`. -/
@[expose] def blindComInvHidingAdv {Msg Com Opening : Type} [DecidableEq Com]
    (C : BlindCom Msg Com Opening) (m₀ m₁ : Msg) (I : Com → ProbComp Opening) :
    TwoStage Unit (MessagePair Msg) Com Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ cStar := do
    let r' ← I cStar
    return decide (C.eval m₀ r' = cStar)

/-- Explicit binding reduction from an opening inverter `I` on `C.eval m₀` challenged at `m₁`. -/
@[expose] def blindComInvBindingAdv {Msg Com Opening : Type}
    (C : BlindCom Msg Com Opening) (m₀ m₁ : Msg) (I : Com → ProbComp Opening) :
    Unit → ProbComp (Commitment.BindingCollision Msg Com Opening) := fun _ => do
  let r₁ ← C.openSample
  let c := C.eval m₁ r₁
  let r₀ ← I c
  return ⟨c, m₀, r₀, m₁, r₁⟩

/-- Concrete reduction lemma: for any `m₀ ≠ m₁`, inverting `r ↦ C.eval m₀ r` succeeds with
probability at most single-slot hiding advantage plus binding-collision probability. -/
theorem blindCom_inversion_le_hiding_add_binding {Msg Com Opening : Type}
    [DecidableEq Msg] [DecidableEq Com]
    (C : BlindCom Msg Com Opening) {m₀ m₁ : Msg} (hne : m₀ ≠ m₁)
    (I : Com → ProbComp Opening) :
    have : Nontrivial Msg := ⟨⟨m₀, m₁, hne⟩⟩
    Experiment.succProbability (inversionExperiment C.openSample (C.eval m₀) I) ≤
      Experiment.advantage
        (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) false)
        (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) true) +
      Experiment.succProbability
        (C.toCommitmentScheme.bindingExperiment (blindComInvBindingAdv C m₀ m₁ I)) := by
  have : Nontrivial Msg := ⟨⟨m₀, m₁, hne⟩⟩
  have hfalse :
      (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) false).eval =
        (inversionExperiment C.openSample (C.eval m₀) I).eval := by
    simp only [Commitment.Scheme.hidingExperiment, BlindCom.toCommitmentScheme,
      blindComInvHidingAdv, lrExperiment, Commitment.Scheme.commitment, MessagePair.select_false,
      inversionExperiment, ↓reduceIte, pmf_norm]
    rfl
  have htrue :
      (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) true).eval =
        (C.toCommitmentScheme.bindingExperiment (blindComInvBindingAdv C m₀ m₁ I)).eval := by
    simp only [Commitment.Scheme.hidingExperiment, Commitment.Scheme.bindingExperiment,
      Commitment.Scheme.isBindingCollision, BlindCom.toCommitmentScheme, blindComInvHidingAdv,
      blindComInvBindingAdv, lrExperiment, Commitment.Scheme.commitment, MessagePair.select_true,
      hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte,
      pmf_norm]
  have htri := Game.advantage_triangle
    (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) false).eval
    (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C m₀ m₁ I) true).eval
    (PMF.pure false)
  simpa only [Experiment.succProbability, Experiment.advantage, Game.advantage_pure_false, hfalse,
    htrue] using htri

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let evalSame (m : Bool) (r : ℕ) : ℕ := if m then 0 else r
    let xsNoColl : List (OpenedMsg Bool ℕ) := [⟨true, 1⟩, ⟨true, 2⟩, ⟨false, 3⟩]
    let xsColl : List (OpenedMsg Bool ℕ) := [⟨true, 1⟩, ⟨false, 0⟩]
    findBindingCollision evalSame xsNoColl = none ∧
    findBindingCollision evalSame xsColl = some ⟨0, true, 1, false, 0⟩ :=
  ⟨rfl, rfl⟩

private example :
    let P : PresentationSystem Bool Bool Bool :=
      ⟨fun s w => s = w, fun _ w => pure w, fun s p => decide (s = p), fun s => pure s⟩
    let extGood : Bool → Bool → Option Bool := fun _ p => some p
    let extWrong : Bool → Bool → Option Bool := fun _ p => some (!p)
    let extBad : Bool → Bool → Option Bool := fun _ _ => none
    let BReplay : ProbOracleComp (fun _ : Bool => Bool) (Option (Bool × Bool)) := do
      let pf ← ProbOracleComp.query true
      return some (true, pf)
    let BFresh : ProbOracleComp (fun _ : Bool => Bool) (Option (Bool × Bool)) :=
      pure (some (true, true))
    (multiExtractFailExperiment P extGood (pure [(true, true)])).succProbability = 0 ∧
    (multiExtractFailExperiment P extWrong (pure [(true, true)])).succProbability = 1 ∧
    (multiExtractFailExperiment P extBad (pure [(true, true)])).succProbability = 1 ∧
    (simExtractFailExperiment P extGood BFresh).succProbability = 0 ∧
    (simExtractFailExperiment P extBad (pure none)).succProbability = 0 ∧
    (simExtractFailExperiment P extBad BReplay).succProbability = 0 ∧
    (simExtractFailExperiment P extBad BFresh).succProbability = 1 := by
  intro P extGood extWrong extBad BReplay BFresh
  have hsound : ∀ s p, P.verify s p = true → ∃ w, extGood s p = some w ∧ P.rel s w :=
    fun s p h => ⟨p, rfl, of_decide_eq_true h⟩
  refine ⟨multiExtractFailExperiment_succProbability_eq_zero_of_sound P extGood hsound _,
    NNReal.eq ?_, NNReal.eq ?_,
    simExtractFailExperiment_succProbability_eq_zero_of_sound P extGood hsound _,
    NNReal.eq ?_, NNReal.eq ?_, NNReal.eq ?_⟩
  · simp only [multiExtractFailExperiment, P, extWrong, Experiment.succProbability,
      Game.succProbability, pmf_norm, List.any_cons, List.any_nil, Bool.not_true, decide_true,
      Bool.true_eq_false, decide_false, Bool.not_false, Bool.and_true, Bool.or_false,
      PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
  · simp only [multiExtractFailExperiment, P, extBad, Experiment.succProbability,
      Game.succProbability, pmf_norm, List.any_cons, List.any_nil, decide_true, Bool.and_true,
      Bool.or_false, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
  · simp only [simExtractFailExperiment, P, extBad, Experiment.succProbability,
      Game.succProbability, ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure,
      pmf_norm, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero,
      NNReal.coe_zero]
  · simp only [simExtractFailExperiment, P, extBad, BReplay, Experiment.succProbability,
      Game.succProbability, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp only [StateT.run, pmf_norm, List.nil_append, List.map_cons, List.map_nil,
      List.mem_singleton, not_true_eq_false, decide_false, Bool.false_and, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero]
  · simp only [simExtractFailExperiment, P, extBad, BFresh, Experiment.succProbability,
      Game.succProbability, ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure,
      pmf_norm, List.map_nil, List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true,
      PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]

private example :
    let C : BlindCom (Fin 2) (Fin 2) (Fin 2) := ⟨ProbComp.unifFin 1, (· + ·)⟩
    let I : Fin 2 → ProbComp (Fin 2) := fun c => pure c
    Experiment.succProbability (inversionExperiment C.openSample (C.eval 0) I) = 1 ∧
    Experiment.advantage
      (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C 0 1 I) false)
      (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C 0 1 I) true) = 0 ∧
    Experiment.succProbability
      (C.toCommitmentScheme.bindingExperiment (blindComInvBindingAdv C 0 1 I)) = 1 := by
  intro C I
  have hinv : (inversionExperiment C.openSample (C.eval 0) I).eval = PMF.pure true := by
    simp only [inversionExperiment, C, I, zero_add, beq_self_eq_true, pmf_norm, PMF.bind_const]
  have hhid (b : Bool) :
      (C.toCommitmentScheme.hidingExperiment (blindComInvHidingAdv C 0 1 I) b).eval =
        PMF.pure true := by
    cases b <;> simp only [Commitment.Scheme.hidingExperiment, BlindCom.toCommitmentScheme,
      blindComInvHidingAdv, lrExperiment, Commitment.Scheme.commitment, MessagePair.select_false,
      MessagePair.select_true, C, I, zero_add, decide_true, ↓reduceIte, pmf_norm, PMF.bind_const]
  have hbind :
      (C.toCommitmentScheme.bindingExperiment (blindComInvBindingAdv C 0 1 I)).eval =
        PMF.pure true := by
    simp only [Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
      BlindCom.toCommitmentScheme, blindComInvBindingAdv, C, I, zero_add,
      show decide ((0 : Fin 2) ≠ 1) = true by decide, decide_true, Bool.and_true, pmf_norm,
      PMF.bind_const]
  refine ⟨NNReal.eq ?_, NNReal.eq ?_, NNReal.eq ?_⟩
  · simp only [Experiment.succProbability, Game.succProbability, hinv, PMF.pure_apply_self,
      ENNReal.toNNReal_one, NNReal.coe_one]
  · simp only [Experiment.advantage, hhid false, hhid true, Game.advantage_self, NNReal.coe_zero]
  · simp only [Experiment.succProbability, Game.succProbability, hbind, PMF.pure_apply_self,
      ENNReal.toNNReal_one, NNReal.coe_one]

private example :
    let otpBlindCom : BlindCom (Fin 2) (Fin 2) (Fin 2) := ⟨ProbComp.unifFin 1, (· + ·)⟩
    let pres (leak : Bool) : PresentationSystem (Fin 2) (Fin 2 × Fin 2) (Fin 2) :=
      ⟨fun c p => p.1 + p.2 = c, fun _ p => pure (if leak then p.2 else 0),
        fun _ _ => true, fun _ => pure 0⟩
    let mkWit : List (Fin 2 × Fin 2) → Unit → Option (Fin 2 × Fin 2) := fun l _ => l.head?
    let D : ProbOracleComp (secretOpeningZKReply (Fin 2) (Fin 2) (Fin 2) Unit (Fin 2)) Bool :=
      ProbOracleComp.query (SecretOpeningZKQuery.commit (Stmt := Fin 2) (AuxWit := Unit) 0) >>=
        fun (cid, c) => ProbOracleComp.query (SecretOpeningZKQuery.prove (Msg := Fin 2) [cid] c ())
          >>= fun pf? => pure (decide (pf? = some c))
    (pres true).rel 0 (0, 0) ∧ ¬ (pres true).rel 1 (0, 0) ∧
    secretOpeningZKAdvantage otpBlindCom (pres false) mkWit D = 0 ∧
    secretOpeningZKAdvantage otpBlindCom (pres true) mkWit D = 1 / 2 ∧
    (∀ useSim, secretOpeningZKOracle otpBlindCom (pres true) mkWit useSim
      (.prove [0] 0 ()) [] = pure (none, [])) ∧
    (∀ useSim, secretOpeningZKOracle otpBlindCom (pres true) mkWit useSim
      (.prove [0] 1 ()) [(0, 0)] = pure (none, [(0, 0)])) := by
  intro otpBlindCom pres mkWit D
  refine ⟨show (0 : Fin 2) + 0 = 0 by decide, show ¬ (0 : Fin 2) + 0 = 1 by decide,
    secretOpeningZKAdvantage_eq_zero_of_eval_eq _ _ _ (fun _ _ _ => rfl) _, NNReal.eq ?_,
    fun _ => rfl, fun useSim => ?_⟩
  · have hrun (u : Bool) :
        (secretOpeningZKExperiment otpBlindCom (pres true) mkWit D u).eval =
          if u then (PMF.uniformOfFintype (Fin 2)).map (fun x => decide (x = 0))
          else PMF.pure true := by
      simp only [secretOpeningZKExperiment, D, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, secretOpeningZKOracle, otpBlindCom, pres, mkWit]
      cases u <;> simp only [StateT.run, List.mapM_cons, List.mapM_nil, List.length_nil,
        List.nil_append, List.getElem?_cons_zero, Option.bind_some, Option.pure_def,
        Option.bind_eq_bind, List.head?_cons, zero_add, Bool.false_eq_true, ↓reduceIte, decide_true,
        pmf_norm, ProbComp.eval_unifFin, PMF.bind_const]
      exact congrArg _ (funext fun x => by fin_cases x <;> rfl)
    rw [secretOpeningZKAdvantage, Experiment.coe_advantage, hrun false, hrun true]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self,
      Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num
  · simp only [secretOpeningZKOracle, List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero,
      Option.bind_some, Option.pure_def, Option.bind_eq_bind, mkWit, List.head?_cons, pres,
      zero_add, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]

end Cslib.Crypto.AnonymousToken.MintPresent
