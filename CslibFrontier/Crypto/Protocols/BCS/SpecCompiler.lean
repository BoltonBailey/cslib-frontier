/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Crypto.Protocols.BCS.ROM

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.List.GetD

/-!
# Generic `Interactive.Spec` to Two-Channel `BCS.PublicCoinIOP` Compiler

This module compiles any plain-model public-coin interactive proof
(`Cslib.Interactive.Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit`) whose
verifier challenge samplers are uniform marginals of a finite alphabet `Chal` into a depth-`0`
`Cslib.Crypto.Protocols.BCS.PublicCoinIOP` (`s.length` rounds, one symbol per round) and lifts
completeness, round-by-round soundness, and round-by-round knowledge soundness directly into
unconditional two-channel BCS random-oracle bounds (`CslibFrontier.Crypto.Protocols.BCS.ROM`).

Because depth-`0` `specToBCS` queries exactly `s.length` symbols unconditionally, the verifier
Merkle query budget `q_V = s.length` is discharged internally via
`BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count` with no side condition on proof opening
path lengths.

## Main definitions

* `Cslib.Crypto.Protocols.BCS.RoundSym`, `.SpecSym`, `.unTagSym`: tagged per-round oracle alphabet
  and symbol decoder.
* `Cslib.Crypto.Protocols.BCS.ChallengeProj`, `.ChallengeProjValid`, `.PerChallengeLe`: uniform
  challenge-projection validity and uniform per-round soundness error dominance.
* `Cslib.Crypto.Protocols.BCS.decodeTranscript`, `.specToBCS`: depth-`0` `PublicCoinIOP` compiler.

## Main results

* `Cslib.Crypto.Protocols.BCS.unTagSym_some_self`, `.unTagSym_none`, `.ChallengeProjValid.append`,
  `.PerChallengeLe.append`, `.PerChallengeLe.iterate`.
* `Cslib.Crypto.Protocols.BCS.specToBCS_queries`, `.length_queries_specToBCS`,
  `.iopVerify_specToBCS`.
* `Cslib.Crypto.Protocols.BCS.specToBCS_complete`, `.specToBCS_rom_complete`.
* `Cslib.Crypto.Protocols.BCS.specToBCS_rbrKnowledgeSound`, `.specToBCS_rom_knowledgeSound`.
* `Cslib.Crypto.Protocols.BCS.specToBCS_rbrSound`, `.specToBCS_rom_sound`.

## References

* E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*
  ([BenSassonChiesaSpooner2016]).
* A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems* ([FiatShamir1986]).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-- Prover payload carried in a single round of a compiled `Spec`: the prover's message in a
`.prover` round, or `Unit` in a `.verifier` round. -/
@[expose] def RoundSym : Round → Type
  | .prover M _ => M
  | .verifier _ => Unit

/-- Tagged oracle symbol alphabet for compiling a `Spec` to a depth-`0` `BCS.PublicCoinIOP`:
`some ⟨i, v⟩` carries round `i`'s payload `v : RoundSym (s.get i)`, and `none` serves as a
canonical default symbol without requiring `Inhabited` on round message types. -/
abbrev SpecSym (s : Spec) : Type :=
  Option (Σ i : Fin s.length, RoundSym (s.get i))

/-- Extract the round-`i` payload from a `SpecSym s`, returning `none` if untagged or mistagged. -/
@[expose] def unTagSym {s : Spec} (i : Fin s.length) : SpecSym s → Option (RoundSym (s.get i))
  | none => none
  | some ⟨j, v⟩ => if h : j = i then some (h ▸ v) else none

/-- Decoding a well-tagged symbol at its own round returns its payload. -/
@[simp, scoped grind =]
theorem unTagSym_some_self {s : Spec} (i : Fin s.length) (v : RoundSym (s.get i)) :
    unTagSym i (some ⟨i, v⟩) = some v := by
  simp [unTagSym]

/-- Decoding the default symbol `none` yields `none`. -/
@[simp, scoped grind =]
theorem unTagSym_none {s : Spec} (i : Fin s.length) :
    unTagSym i (none : SpecSym s) = none :=
  rfl

/-- Per-challenge projection maps from a uniform BCS challenge alphabet `Chal` into each verifier
round's challenge type in `s`. -/
abbrev ChallengeProj (Chal : Type) (s : Spec) : Type :=
  PerChallenge (fun C => Chal → C) s

/-- Every verifier round's sampler in `smp` equals the pushforward of `PMF.uniformOfFintype Chal`
along the corresponding projection in `proj`. -/
@[expose] def ChallengeProjValid (Chal : Type) [Fintype Chal] [Nonempty Chal] :
    (s : Spec) → PerChallenge ProbComp s → ChallengeProj Chal s → Prop
  | [], _, _ => True
  | .prover _ _ :: s, smp, proj => ChallengeProjValid Chal s smp proj
  | .verifier _ :: s, smp, proj =>
      ProbComp.eval smp.1 = (PMF.uniformOfFintype Chal).map proj.1 ∧
        ChallengeProjValid Chal s smp.2 proj.2

/-- `ChallengeProjValid` composes under `PerChallenge.append`. -/
theorem ChallengeProjValid.append {Chal : Type} [Fintype Chal] [Nonempty Chal]
    {s₁ s₂ : Spec} {smp₁ : PerChallenge ProbComp s₁} {smp₂ : PerChallenge ProbComp s₂}
    {proj₁ : ChallengeProj Chal s₁} {proj₂ : ChallengeProj Chal s₂}
    (h₁ : ChallengeProjValid Chal s₁ smp₁ proj₁)
    (h₂ : ChallengeProjValid Chal s₂ smp₂ proj₂) :
    ChallengeProjValid Chal (s₁ ++ s₂)
      (PerChallenge.append s₁ s₂ smp₁ smp₂) (PerChallenge.append s₁ s₂ proj₁ proj₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons r s₁ ih =>
    cases r with
    | prover M I => exact ih h₁
    | verifier C => exact ⟨h₁.1, ih h₁.2⟩

/-- Every verifier round's per-round error in `ε` is at most `εMax`. -/
@[expose] def PerChallengeLe (εMax : ℝ≥0∞) :
    (s : Spec) → PerChallenge (fun _ => ℝ≥0∞) s → Prop
  | [], _ => True
  | .prover _ _ :: s, ε => PerChallengeLe εMax s ε
  | .verifier _ :: s, ε => ε.1 ≤ εMax ∧ PerChallengeLe εMax s ε.2

/-- `PerChallengeLe` composes under `PerChallenge.append`. -/
theorem PerChallengeLe.append {εMax : ℝ≥0∞} {s₁ s₂ : Spec}
    {ε₁ : PerChallenge (fun _ => ℝ≥0∞) s₁} {ε₂ : PerChallenge (fun _ => ℝ≥0∞) s₂}
    (h₁ : PerChallengeLe εMax s₁ ε₁) (h₂ : PerChallengeLe εMax s₂ ε₂) :
    PerChallengeLe εMax (s₁ ++ s₂) (PerChallenge.append s₁ s₂ ε₁ ε₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons r s₁ ih =>
    cases r with
    | prover M I => exact ih h₁
    | verifier C => exact ⟨h₁.1, ih h₁.2⟩

/-- `PerChallengeLe` composes under `PerChallenge.iterate`. -/
theorem PerChallengeLe.iterate {εMax : ℝ≥0∞} {s : ℕ → Spec}
    {ε : (i : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (s i)} {k : ℕ}
    (h : ∀ i < k, PerChallengeLe εMax (s i) (ε i)) :
    PerChallengeLe εMax (iterSpec s k) (PerChallenge.iterate ε k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).append (h k (Nat.lt_succ_self k))

private noncomputable def pickSupport {α : Type*} (p : PMF α) : α :=
  p.support_nonempty.choose

private lemma pickSupport_mem_support {α : Type*} (p : PMF α) :
    pickSupport p ∈ p.support :=
  p.support_nonempty.choose_spec

private noncomputable def evalStrategyAt {Chal α : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ProverStrategy (ProbOracleComp OracleSpec.empty) s α →
      (j : Fin s.length) → (Fin j.val → Chal) → RoundSym (s.get j)
  | [], _, _, j, _ => j.elim0
  | .prover _ _ :: _, _, st, ⟨0, _⟩, _ => (pickSupport (plainLaw st)).1
  | .prover _ _ :: s, proj, st, ⟨j + 1, hj⟩, prev =>
      evalStrategyAt s proj (pickSupport (plainLaw st)).2
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun i => prev i.succ)
  | .verifier _ :: _, _, _, ⟨0, _⟩, _ => ()
  | .verifier _ :: s, proj, st, ⟨j + 1, hj⟩, prev =>
      let c := proj.1 (prev ⟨0, Nat.zero_lt_succ j⟩)
      let st' := pickSupport (plainLaw (st c))
      evalStrategyAt s proj.2 st' ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun i => prev i.succ)

private noncomputable def strategyTranscript {Chal α : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ProverStrategy (ProbOracleComp OracleSpec.empty) s α →
      (Fin s.length → Chal) → Transcript s × α
  | [], _, a, _ => ((), a)
  | .prover _ _ :: s, proj, st, chals =>
      let p := pickSupport (plainLaw st)
      let res := strategyTranscript s proj p.2 (fun i => chals i.succ)
      ((p.1, res.1), res.2)
  | .verifier _ :: s, proj, st, chals =>
      let c := proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)
      let st' := pickSupport (plainLaw (st c))
      let res := strategyTranscript s proj.2 st' (fun i => chals i.succ)
      ((c, res.1), res.2)

private lemma strategyTranscript_mem_support {Chal α : Type} [Fintype Chal] [Nonempty Chal] :
    ∀ (s : Spec) (smp : PerChallenge ProbComp s) (proj : ChallengeProj Chal s),
      ChallengeProjValid Chal s smp proj →
      ∀ (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α) (chals : Fin s.length → Chal),
        strategyTranscript s proj st chals ∈ (plainLaw (runStrategy s smp st)).support
  | [], _, _, _, _, _ => by
      simp [strategyTranscript, runStrategy]
  | .prover _ _ :: s, smp, proj, hproj, st, chals => by
      simp only [strategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      refine ⟨pickSupport (plainLaw st), pickSupport_mem_support (plainLaw st),
        strategyTranscript s proj (pickSupport (plainLaw st)).2 (fun i => chals i.succ),
        strategyTranscript_mem_support s smp proj hproj _ _, rfl⟩
  | .verifier _ :: s, smp, proj, hproj, st, chals => by
      simp only [strategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      have hc : proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩) ∈ (ProbComp.eval smp.1).support := by
        rw [hproj.1, PMF.mem_support_map_iff]
        exact ⟨chals ⟨0, Nat.zero_lt_succ _⟩,
          Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
      refine ⟨proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩), hc,
        pickSupport (plainLaw (st (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)))),
        pickSupport_mem_support _,
        strategyTranscript s proj.2 _ (fun i => chals i.succ),
        strategyTranscript_mem_support s smp.2 proj.2 hproj.2 _ _, rfl⟩

/-- Decode a well-tagged per-round payload family `msgs` together with BCS challenges `chals` into
an `Interactive.Spec.Transcript s`. -/
@[expose] def decodeTranscript {Chal : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ((i : Fin s.length) → Option (RoundSym (s.get i))) →
      (Fin s.length → Chal) → Option (Transcript s)
  | [], _, _, _ => some ()
  | .prover _ _ :: s, proj, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some m =>
          (decodeTranscript s proj (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun τ => (m, τ)
  | .verifier _ :: s, proj, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some () =>
          (decodeTranscript s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun τ => (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩), τ)

private lemma decodeTranscript_evalStrategyAt {Chal α : Type} :
    ∀ (s : Spec) (proj : ChallengeProj Chal s)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α) (chals : Fin s.length → Chal),
      decodeTranscript s proj
          (fun i => some (evalStrategyAt s proj st i (prefixChallenges chals i))) chals =
        some (strategyTranscript s proj st chals).1
  | [], _, _, _ => rfl
  | .prover _ _ :: s, proj, st, chals => by
      simp only [decodeTranscript, evalStrategyAt, strategyTranscript]
      have harg :
          (fun i : Fin s.length =>
            some (evalStrategyAt (.prover _ _ :: s) proj st i.succ
              (prefixChallenges chals i.succ))) =
          (fun i : Fin s.length =>
            some (evalStrategyAt s proj (pickSupport (plainLaw st)).2 i
              (prefixChallenges (fun k => chals k.succ) i))) := funext fun ⟨_, _⟩ => rfl
      rw [harg, decodeTranscript_evalStrategyAt s proj _ (fun i => chals i.succ)]
      rfl
  | .verifier _ :: s, proj, st, chals => by
      simp only [decodeTranscript, evalStrategyAt, strategyTranscript]
      have harg :
          (fun i : Fin s.length =>
            some (evalStrategyAt (.verifier _ :: s) proj st i.succ
              (prefixChallenges chals i.succ))) =
          (fun i : Fin s.length =>
            some (evalStrategyAt s proj.2
              (pickSupport (plainLaw (st (proj.1 (chals ⟨0, Nat.zero_lt_succ _⟩)))))
              i (prefixChallenges (fun k => chals k.succ) i))) := funext fun ⟨_, _⟩ => rfl
      rw [harg, decodeTranscript_evalStrategyAt s proj.2 _ (fun i => chals i.succ)]
      rfl

/-- Compile any plain-model interactive proof `R : Reduction ... s Stmt Wit Unit Unit` together
with a uniform challenge projection `proj : ChallengeProj Chal s` into a depth-`0`
`BCS.PublicCoinIOP` with `s.length` rounds and alphabet `SpecSym s`. -/
noncomputable def specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) :
    PublicCoinIOP s.length 0 Stmt Wit (SpecSym s) Chal where
  proveRound j x w prev _ :=
    some ⟨j, evalStrategyAt s proj (pickSupport (plainLaw (R.prover x w))) j prev⟩
  queries _ _ := List.ofFn fun j : Fin s.length => (j, 0)
  decide x chals ans :=
    match decodeTranscript s proj (fun i => unTagSym i (ans.getD i.val none)) chals with
    | none => false
    | some τ => (R.verifier.outputOn x τ).isSome

/-- Query list of `specToBCS R proj`: reads index `0` of every round's depth-`0` oracle table. -/
@[simp, scoped grind =]
theorem specToBCS_queries {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal) :
    (specToBCS R proj).queries x chals = List.ofFn fun j : Fin s.length => (j, 0) := by
  rfl

/-- Every query list of `specToBCS R proj` has exact length `s.length`. -/
@[scoped grind =]
theorem length_queries_specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal) :
    ((specToBCS R proj).queries x chals).length = s.length := by
  simp [specToBCS_queries]

/-- Explicit characterization of `iopVerify` on `specToBCS R proj`: decodes all `s.length` round
symbols with `decodeTranscript` and checks `(R.verifier.outputOn x τ).isSome`. -/
theorem iopVerify_specToBCS {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (x : Stmt) (chals : Fin s.length → Chal)
    (oracles : Fin s.length → OracleTable 0 (SpecSym s)) :
    iopVerify (specToBCS R proj) x chals oracles =
      match decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals with
      | none => false
      | some τ => (R.verifier.outputOn x τ).isSome := by
  simp only [iopVerify, iopAnswers, specToBCS]
  have hfn : (fun i : Fin s.length =>
      unTagSym i (((List.ofFn fun j : Fin s.length => (j, (0 : Fin (2 ^ 0)))).map
        fun p => oracles p.1 p.2).getD i.val none)) =
      fun i : Fin s.length => unTagSym i (oracles i 0) := by
    funext i
    have hlt : i.val < ((List.ofFn fun j : Fin s.length => (j, (0 : Fin (2 ^ 0)))).map
        fun p => oracles p.1 p.2).length := by simp
    rw [List.getD_eq_getElem _ _ hlt]
    simp
  rw [hfn]
  rfl

/-- **Completeness of `specToBCS`**: any `0`-error plain-model complete reduction with valid
uniform challenge projections compiles to a perfectly complete `BCS.PublicCoinIOP`. -/
theorem specToBCS_complete {s : Spec} {Stmt Wit Chal : Type} [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {proj : ChallengeProj Chal s}
    (hComp : R.Complete World.plain rel Accept 0)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj) :
    IOPCompleteness (specToBCS R proj) rel := by
  intro x w hrel chals
  rw [iopVerify_specToBCS]
  set res := strategyTranscript s proj (pickSupport (plainLaw (R.prover x w))) chals
  have hdec : decodeTranscript s proj
      (fun i => unTagSym i (iopProverOracles (specToBCS R proj) x w chals i 0)) chals =
      some res.1 := by
    simp only [iopProverOracles, specToBCS, unTagSym_some_self]
    exact decodeTranscript_evalStrategyAt s proj _ chals
  rw [hdec]
  change (R.verifier.outputOn x res.1).isSome = true
  have hmem_run :
      res ∈ (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).support := by
    rw [plainLaw_bind, PMF.mem_support_bind_iff]
    exact ⟨pickSupport (plainLaw (R.prover x w)), pickSupport_mem_support _,
      strategyTranscript_mem_support s R.verifier.samplers proj hProj _ chals⟩
  have h0 := hComp x w hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    nonpos_iff_eq_zero] at h0
  have hres : R.verifier.outputOn x res.1 = some res.2.1 := by
    by_contra hne
    have hle : (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)) res ≤ 0 := by
      rw [← h0, ← PMF.toOuterMeasure_apply_singleton]
      exact MeasureTheory.measure_mono fun y hy => by subst hy; exact fun h => hne h.1
    exact (PMF.mem_support_iff _ _).mp hmem_run (nonpos_iff_eq_zero.mp hle)
  simp [hres]

/-- **Perfect completeness in the lazy two-channel BCS ROM**: `specToBCS R proj` accepts every
valid statement-witness pair with probability `1` (`= PMF.pure true`). -/
theorem specToBCS_rom_complete {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {proj : ChallengeProj Chal s}
    (hComp : R.Complete World.plain rel Accept 0)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (encSym : SpecSym s → List Bool) {x : Stmt} {w : Wit} (hrel : rel x w) (σ : ℕ) :
    bcsHonestROMGame (specToBCS R proj) encSym x w σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true (specToBCS_complete hComp hProj) encSym hrel σ

/-! #### Round-by-round soundness & knowledge soundness bridges (`Spec` → `BCS`) -/

private def transcriptToPrefix : (s : Spec) → Transcript s → Prefix s
  | [], () => ()
  | _ :: s, (m, τ) => some (m, transcriptToPrefix s τ)

private lemma rbrFrom_not_wins_of_not_S :
    ∀ {s : Spec} {smp : PerChallenge ProbComp s} {ε : PerChallenge (fun _ => ℝ≥0∞) s}
      {S : Prefix s → Prop} {wins : Transcript s → Prop},
      RbrFrom s smp ε S wins → ∀ τ, ¬ S (transcriptToPrefix s τ) → ¬ wins τ
  | [], _, _, _, _, h, (), hS => h hS
  | .prover _ _ :: _, _, _, _, _, h, (m, τ), hS => rbrFrom_not_wins_of_not_S (h.2 m) τ hS
  | .verifier _ :: _, _, _, _, _, h, (c, τ), hS => rbrFrom_not_wins_of_not_S (h.2 c) τ hS

private def prefMsgs {s : Spec} {Chal : Type}
    (pref : List (OracleTable 0 (SpecSym s) × Chal)) (i : Fin s.length) :
    Option (RoundSym (s.get i)) :=
  match pref[i.val]? with
  | none => none
  | some (π, _) => unTagSym i (π 0)

private def prefChals {s : Spec} {Chal : Type}
    (pref : List (OracleTable 0 (SpecSym s) × Chal)) (i : Fin s.length) : Option Chal :=
  match pref[i.val]? with
  | none => none
  | some (_, c) => some c

private def decodePrefix {Chal : Type} :
    (s : Spec) → ChallengeProj Chal s →
      ℕ → ((i : Fin s.length) → Option (RoundSym (s.get i))) →
      (Fin s.length → Option Chal) → Option (Prefix s)
  | [], _, 0, _, _ => some ()
  | [], _, _ + 1, _, _ => none
  | _ :: _, _, 0, _, _ => some none
  | .prover _ _ :: s, proj, n + 1, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => none
      | some m =>
          (decodePrefix s proj n (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun p => some (m, p)
  | .verifier _ :: s, proj, n + 1, msgs, chals =>
      match msgs ⟨0, Nat.zero_lt_succ _⟩, chals ⟨0, Nat.zero_lt_succ _⟩ with
      | some (), some c =>
          (decodePrefix s proj.2 n (fun i => msgs i.succ) (fun i => chals i.succ)).map
            fun p => some (proj.1 c, p)
      | _, _ => none

private lemma decodePrefix_zero {Chal : Type} (s : Spec) (proj : ChallengeProj Chal s)
    (msgs : (i : Fin s.length) → Option (RoundSym (s.get i))) (chals : Fin s.length → Option Chal) :
    decodePrefix s proj 0 msgs chals = some (Prefix.empty s) := by
  cases s <;> rfl

private lemma decodePrefix_full {Chal : Type} :
    ∀ (s : Spec) (proj : ChallengeProj Chal s)
      (msgs : (i : Fin s.length) → Option (RoundSym (s.get i))) (chals : Fin s.length → Chal),
      decodePrefix s proj s.length msgs (fun i => some (chals i)) =
        (decodeTranscript s proj msgs chals).map (transcriptToPrefix s)
  | [], _, _, _ => rfl
  | .prover _ _ :: s, proj, msgs, chals => by
      simp only [List.length_cons, decodePrefix, decodeTranscript]
      cases msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rfl
      | some m =>
        rw [decodePrefix_full s proj (fun i => msgs i.succ) (fun i => chals i.succ)]
        cases decodeTranscript s proj (fun i => msgs i.succ) (fun i => chals i.succ) <;> rfl
  | .verifier _ :: s, proj, msgs, chals => by
      simp only [List.length_cons, decodePrefix, decodeTranscript]
      cases msgs ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rfl
      | some u =>
        cases u
        rw [decodePrefix_full s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ)]
        cases decodeTranscript s proj.2 (fun i => msgs i.succ) (fun i => chals i.succ) <;> rfl

private def isDoomedOpt {α : Type} (S : α → Prop) : Option α → Prop
  | none => True
  | some a => ¬ S a

private lemma isDoomedOpt_map {α β : Type} (f : α → β) (S : β → Prop) (o : Option α) :
    isDoomedOpt S (o.map f) = isDoomedOpt (fun a => S (f a)) o := by
  cases o <;> rfl

private lemma measure_le_of_doomed {α β : Type} {μ : PMF α} {S : β → Prop}
    {f : α → Option β} {ε : ℝ≥0∞} (h : ∀ c, isDoomedOpt S (f c)) :
    μ.toOuterMeasure {c | ¬ isDoomedOpt S (f c)} ≤ ε := by
  have hempty : {c | ¬ isDoomedOpt S (f c)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun c hc =>
    hc (h c)
  rw [hempty, MeasureTheory.measure_empty]
  exact zero_le

private lemma decodePrefix_escape_le {Chal : Type} [Fintype Chal] [Nonempty Chal] {εMax : ℝ≥0∞} :
    ∀ (s : Spec) (smp : PerChallenge ProbComp s) (proj : ChallengeProj Chal s)
      (ε : PerChallenge (fun _ => ℝ≥0∞) s) (S : Prefix s → Prop) (wins : Transcript s → Prop),
      ChallengeProjValid Chal s smp proj →
      PerChallengeLe εMax s ε →
      RbrFrom s smp ε S wins →
      ∀ (n : ℕ)
        (msgs₁ : (i : Fin s.length) → Option (RoundSym (s.get i)))
        (chals₁ : Fin s.length → Option Chal)
        (msgs₂ : (i : Fin s.length) → Option (RoundSym (s.get i)))
        (chals₂ : Chal → Fin s.length → Option Chal),
        (∀ i : Fin s.length, i.val < n → msgs₂ i = msgs₁ i ∧ ∀ c, chals₂ c i = chals₁ i) →
        (∀ i : Fin s.length, i.val = n → ∀ c, chals₂ c i = some c) →
        isDoomedOpt S (decodePrefix s proj n msgs₁ chals₁) →
        (PMF.uniformOfFintype Chal).toOuterMeasure
            {c | ¬ isDoomedOpt S (decodePrefix s proj (n + 1) msgs₂ (chals₂ c))} ≤ εMax
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [decodePrefix, isDoomedOpt]
  | .prover _ _ :: _, _, _, _, _, _, _, _, hrbr, 0, _, _, msgs₂, _, _, _, hdoomed => by
      simp only [decodePrefix, isDoomedOpt] at hdoomed
      cases hm : msgs₂ ⟨0, Nat.zero_lt_succ _⟩ with
      | none => exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, hm, isDoomedOpt])
      | some m => exact measure_le_of_doomed (fun _ => by
          simpa only [decodePrefix, hm, decodePrefix_zero, Option.map_some, isDoomedOpt] using
            hrbr.1 hdoomed m)
  | .verifier _ :: s, _, proj, _, S, _, hproj, hle, hrbr, 0, _, _, msgs₂, chals₂, _, hAt,
      hdoomed => by
      simp only [decodePrefix, isDoomedOpt] at hdoomed
      cases hm : msgs₂ ⟨0, Nat.zero_lt_succ _⟩ with
      | none => exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, hm, isDoomedOpt])
      | some u =>
        cases u
        have hch := hAt ⟨0, Nat.zero_lt_succ _⟩ rfl
        have hset :
            {c | ¬ isDoomedOpt S (decodePrefix (.verifier _ :: s) proj 1 msgs₂ (chals₂ c))} =
              proj.1 ⁻¹' {c | S (some (c, Prefix.empty s))} := Set.ext fun c => by
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, decodePrefix, hm, hch c,
            decodePrefix_zero, Option.map_some, isDoomedOpt, not_not]
        rw [hset, ← PMF.toOuterMeasure_map_apply, ← hproj.1]
        exact (hrbr.1 hdoomed).trans hle.1
  | .prover _ _ :: s, smp, proj, ε, S, wins, hproj, hle, hrbr, n + 1, msgs₁, chals₁, msgs₂, chals₂,
      hLt, hAt, hdoomed => by
      have h0 := (hLt ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ n)).1
      cases hm : msgs₁ ⟨0, Nat.zero_lt_succ _⟩ with
      | none =>
        exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, h0, hm, isDoomedOpt])
      | some m =>
        simp only [decodePrefix, hm, h0, isDoomedOpt_map] at hdoomed ⊢
        exact decodePrefix_escape_le s smp proj ε (fun p => S (some (m, p))) (fun τ => wins (m, τ))
          hproj hle (hrbr.2 m) n (fun i => msgs₁ i.succ) (fun i => chals₁ i.succ)
          (fun i => msgs₂ i.succ) (fun c i => chals₂ c i.succ)
          (fun i hi => hLt i.succ (Nat.succ_lt_succ hi))
          (fun i hi => hAt i.succ (by simp [hi])) hdoomed
  | .verifier _ :: s, smp, proj, ε, S, wins, hproj, hle, hrbr, n + 1, msgs₁, chals₁, msgs₂, chals₂,
      hLt, hAt, hdoomed => by
      have h0 := hLt ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ n)
      cases hm : msgs₁ ⟨0, Nat.zero_lt_succ _⟩ with
      | none =>
        exact measure_le_of_doomed (fun _ => by simp only [decodePrefix, h0.1, hm, isDoomedOpt])
      | some u =>
        cases u
        cases hc0 : chals₁ ⟨0, Nat.zero_lt_succ _⟩ with
        | none => exact measure_le_of_doomed (fun c => by
            simp only [decodePrefix, h0.1, hm, h0.2 c, hc0, isDoomedOpt])
        | some c₀ =>
          simp only [decodePrefix, hm, hc0, h0.1, h0.2, isDoomedOpt_map] at hdoomed ⊢
          exact decodePrefix_escape_le s smp.2 proj.2 ε.2
            (fun p => S (some (proj.1 c₀, p))) (fun τ => wins (proj.1 c₀, τ))
            hproj.2 hle.2 (hrbr.2 (proj.1 c₀)) n (fun i => msgs₁ i.succ) (fun i => chals₁ i.succ)
            (fun i => msgs₂ i.succ) (fun c i => chals₂ c i.succ)
            (fun i hi => hLt i.succ (Nat.succ_lt_succ hi))
            (fun i hi => hAt i.succ (by simp [hi])) hdoomed

private def specDoomed {s : Spec} {Chal : Type} (proj : ChallengeProj Chal s)
    (S : Prefix s → Prop) (pref : List (OracleTable 0 (SpecSym s) × Chal)) : Prop :=
  isDoomedOpt S (decodePrefix s proj pref.length (prefMsgs pref) (prefChals pref))

private lemma specDoomed_not_S_of_decode {s : Spec} {Chal : Type} (proj : ChallengeProj Chal s)
    {S : Prefix s → Prop} {oracles : Fin s.length → OracleTable 0 (SpecSym s)}
    {chals : Fin s.length → Chal} {τ : Transcript s}
    (hdoomed : specDoomed proj S (List.ofFn fun j : Fin s.length => (oracles j, chals j)))
    (hdec : decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ) :
    ¬ S (transcriptToPrefix s τ) := by
  have hmsgs : prefMsgs (List.ofFn fun j : Fin s.length => (oracles j, chals j)) =
      fun i => unTagSym i (oracles i 0) := funext fun i => by simp [prefMsgs]
  have hch : prefChals (List.ofFn fun j : Fin s.length => (oracles j, chals j)) =
      fun i => some (chals i) := funext fun i => by simp [prefChals]
  simpa only [specDoomed, List.length_ofFn, hmsgs, hch, decodePrefix_full, hdec, Option.map_some,
    isDoomedOpt] using hdoomed

private lemma specDoomed_escape_le {s : Spec} {Chal : Type} [Fintype Chal] [Nonempty Chal]
    {smp : PerChallenge ProbComp s} {proj : ChallengeProj Chal s}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {εMax : ℝ≥0∞} {S : Prefix s → Prop}
    {wins : Transcript s → Prop}
    (hProj : ChallengeProjValid Chal s smp proj) (hLe : PerChallengeLe εMax s ε)
    (hround : RbrFrom s smp ε S wins)
    (pref : List (OracleTable 0 (SpecSym s) × Chal)) (π : OracleTable 0 (SpecSym s))
    (hdoomed : specDoomed proj S pref) :
    (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ specDoomed proj S (pref ++ [(π, c)])} ≤
      εMax := by
  let msgs₂ : (i : Fin s.length) → Option (RoundSym (s.get i)) :=
    fun i => if i.val < pref.length then prefMsgs pref i
      else if i.val = pref.length then unTagSym i (π 0) else none
  have hmsgs_const : ∀ c : Chal, prefMsgs (pref ++ [(π, c)]) = msgs₂ :=
    fun c => funext fun i => by
      dsimp only [msgs₂]
      split_ifs with hlt heq
      · simp [prefMsgs, List.getElem?_append_left hlt]
      · simp [prefMsgs, heq]
      · simp [prefMsgs, List.getElem?_eq_none (by simp; omega : (pref ++ [(π, c)]).length ≤ i.val)]
  have heq_set : {c : Chal | ¬ specDoomed proj S (pref ++ [(π, c)])} =
      {c : Chal | ¬ isDoomedOpt S
        (decodePrefix s proj (pref.length + 1) msgs₂ (prefChals (pref ++ [(π, c)])))} :=
    Set.ext fun c => by
      simp only [Set.mem_ofPred_eq, specDoomed, List.length_append, List.length_singleton,
        hmsgs_const c]
  rw [heq_set]
  exact decodePrefix_escape_le s smp proj ε S wins hProj hLe hround pref.length
    (prefMsgs pref) (prefChals pref) msgs₂ (fun c => prefChals (pref ++ [(π, c)]))
    (fun i hi =>
      ⟨by simp [msgs₂, hi], fun c => by simp [prefChals, List.getElem?_append_left hi]⟩)
    (fun i hi c => by simp [prefChals, hi]) hdoomed

private lemma specToBCS_mtCost {s : Spec} {Stmt Wit Chal : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit)
    (proj : ChallengeProj Chal s) (encSym : SpecSym s → List Bool)
    (x : Stmt) (prf : BCSProof s.length (SpecSym s)) :
    IsCostBounded bcsMTCost (bcsVerifyROM (specToBCS R proj) encSym x prf) s.length := by
  simpa only [Nat.zero_add, mul_one] using
    isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count (specToBCS R proj) encSym x prf
      (q_iop := s.length) (fun chals => (length_queries_specToBCS R proj x chals).le)

/-- **Round-by-round knowledge soundness bridge (`Spec` → `BCS`)**: lifts
`Interactive.Verifier.RbrKnowledgeSound` with uniform per-round error bound `εMax` and a compatible
oracle-table extractor `iopExtract` into `BCS.IOPDeterministicRoundByRoundKnowledgeSoundness` with
per-round challenge escape probability at most `εMax`. -/
theorem specToBCS_rbrKnowledgeSound {s : Spec} {Stmt Wit Chal : Type}
    [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    (iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit)
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ()) :
    ∃ (doomed : Stmt → List (OracleTable 0 (SpecSym s) × Chal) → Prop)
      (goodStep : Stmt → List (OracleTable 0 (SpecSym s) × Chal) →
        OracleTable 0 (SpecSym s) → Chal → Prop),
      IOPDeterministicRoundByRoundKnowledgeSoundness (specToBCS R proj) rel iopExtract doomed
        goodStep ∧
      ∀ x pref π, doomed x pref →
        (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ εMax := by
  obtain ⟨S, hinit, hround⟩ := hRbr
  refine ⟨fun x => specDoomed proj (S x),
    fun x pref π c => specDoomed proj (S x) (pref ++ [(π, c)]),
    ⟨fun x => by
        simpa only [specDoomed, List.length_nil, decodePrefix_zero, isDoomedOpt] using hinit x,
      fun _ _ _ _ _ h => h, ?_⟩,
    fun x pref π hd => specDoomed_escape_le hProj hLe (hround x) pref π hd⟩
  intro x oracles chals hdoomed hver
  rw [iopVerify_specToBCS] at hver
  cases hdec : decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals with
  | none => simp [hdec] at hver
  | some τ =>
    rw [hdec] at hver
    obtain ⟨u, hout⟩ := Option.isSome_iff_exists.mp hver
    have hnotS := specDoomed_not_S_of_decode proj hdoomed hdec
    rw [hExtCompat x oracles chals τ hdec]
    by_contra hnotRel
    exact rbrFrom_not_wins_of_not_S (hround x) τ hnotS ⟨u, (), hout, trivial, hnotRel⟩

/-- **Adaptive straight-line two-channel BCS ROM knowledge soundness** for `specToBCS R proj`
(unconditional in `prf`, with verifier Merkle query budget `s.length` discharged via
`isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count`). -/
theorem specToBCS_rom_knowledgeSound {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {rel : Stmt → Wit → Prop} {E : Stmt → Transcript s → Unit → Wit}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrKnowledgeSound rel Accept E ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    {iopExtract : Stmt → (Fin s.length → OracleTable 0 (SpecSym s)) → Wit}
    (hExtCompat : ∀ x (oracles : Fin s.length → OracleTable 0 (SpecSym s)) chals τ,
      decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals = some τ →
      iopExtract x oracles = E x τ ())
    {encSym : SpecSym s → List Bool} {decSym : List Bool → SpecSym s}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof s.length (SpecSym s))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    bcsKnowledgeSoundnessGame (specToBCS R proj) rel iopExtract encSym decSym none P σ true ≤
      ((t_FS + s.length : ℕ) : ℝ≥0∞) *
          (εMax + ((t_FS + s.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + s.length : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + s.length) + s.length * (t_FS + s.length) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hks, hescape⟩ :=
    specToBCS_rbrKnowledgeSound hRbr hProj hLe iopExtract hExtCompat
  exact bcsROMKnowledgeSoundness_bound_of_prover_verifier hks hescape hdec none σ hMT hFS
    fun x prf _ => specToBCS_mtCost R proj encSym x prf

/-- **Round-by-round soundness bridge (`Spec` → `BCS`)**: lifts any plain-model
`Interactive.Verifier.RbrSound lang (language Accept) ε` with uniform per-round error bound `εMax`
directly into `BCS.IOPRoundByRoundSoundness` (without requiring a witness extractor). -/
theorem specToBCS_rbrSound {s : Spec} {Stmt Wit Chal : Type}
    [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {lang : Set Stmt} {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrSound lang (language Accept) ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε) :
    ∃ (doomed : Stmt → List (OracleTable 0 (SpecSym s) × Chal) → Prop)
      (goodStep : Stmt → List (OracleTable 0 (SpecSym s) × Chal) →
        OracleTable 0 (SpecSym s) → Chal → Prop),
      IOPRoundByRoundSoundness (specToBCS R proj) lang doomed goodStep ∧
      ∀ x ∉ lang, ∀ pref π, doomed x pref →
        (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ εMax := by
  obtain ⟨S, hinit, hround⟩ := hRbr
  refine ⟨fun x => specDoomed proj (S x),
    fun x pref π c => specDoomed proj (S x) (pref ++ [(π, c)]),
    ⟨fun x hx => by
        simpa only [specDoomed, List.length_nil, decodePrefix_zero, isDoomedOpt] using hinit x hx,
      fun _ _ _ _ _ h => h, ?_⟩,
    fun x _ pref π hd => specDoomed_escape_le hProj hLe (hround x) pref π hd⟩
  intro x oracles chals hdoomed
  rw [iopVerify_specToBCS]
  cases hdec : decodeTranscript s proj (fun i => unTagSym i (oracles i 0)) chals with
  | none => rfl
  | some τ =>
    have hnotS := specDoomed_not_S_of_decode proj hdoomed hdec
    cases hout : R.verifier.outputOn x τ with
    | none => simp [hout]
    | some u =>
      exact False.elim (rbrFrom_not_wins_of_not_S (hround x) τ hnotS ⟨u, ⟨(), trivial⟩, hout⟩)

/-- **Adaptive two-channel BCS ROM soundness** for `specToBCS R proj` on `lang`, lifting
`Interactive.Verifier.RbrSound` directly (unconditional in `prf`, with verifier Merkle query
budget `s.length`). -/
theorem specToBCS_rom_sound {s : Spec} {Stmt Wit Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {R : Reduction OracleSpec.empty OracleSpec.empty s Stmt Wit Unit Unit}
    {lang : Set Stmt} {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    {proj : ChallengeProj Chal s} {εMax : ℝ≥0∞}
    (hRbr : R.verifier.RbrSound lang (language Accept) ε)
    (hProj : ChallengeProjValid Chal s R.verifier.samplers proj)
    (hLe : PerChallengeLe εMax s ε)
    {encSym : SpecSym s → List Bool} {decSym : List Bool → SpecSym s}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof s.length (SpecSym s))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    bcsSoundnessGame (specToBCS R proj) encSym lang P σ true ≤
      ((t_FS + s.length : ℕ) : ℝ≥0∞) *
          (εMax + ((t_FS + s.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + s.length : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + s.length) + s.length * (t_FS + s.length) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  obtain ⟨doomed, goodStep, hsnd, hescape⟩ := specToBCS_rbrSound hRbr hProj hLe
  exact bcsROMSoundness_bound_of_prover_verifier hsnd hescape hdec none σ hMT hFS
    fun x prf _ => specToBCS_mtCost R proj encSym x prf

end Cslib.Crypto.Protocols.BCS
