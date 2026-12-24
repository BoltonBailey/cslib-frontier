/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Soundness
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Levin
public import CslibFrontier.Crypto.Computational.GMW.Sequential.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness-amplified `ZKProof` builders for NP with uniform generable zero knowledge

This module packages the `k n`-fold sequential repetition of the masked-3SAT protocol from
`CslibFrontier.Crypto.Computational.GMW.Sequential` and its witness-free simulator from
`CslibFrontier.Crypto.Computational.GMW.Sequential.Simulator` into `ZKProof` systems with soundness
error `(1 / 3) ^ (k n)` and uniform `GenerableZeroKnowledge` only (zero knowledge restricted to
`(instance, witness)` families generated from `1^n` in deterministic polynomial time, #6044, rather
than Goldreich's auxiliary-input GMW theorem of [Goldreich1998Fragments], Definition 4.3.8 and
Theorem 4.4.10, proved under nonuniform one-way functions in
`Cslib.Crypto.NonuniformOneWay.exists_zkProof_of_mem_NP` and
`Cslib.Crypto.NonuniformOneWay.exists_zkProof_of_npRelation`):

* `Cslib.Crypto.efficientProver_gmwSeqProver`: uniform strict-PPT stateful next-message prover
  realization (`EfficientProver`) for `GMW.gmwSeqProver`.
* `Cslib.Crypto.PseudorandomGenerator.zkProofOfReduction`: for any polynomial-time Karp reduction
  `f : α → CNF ℕ` to `ThreeSAT` and any polynomial-time repetition schedule `k : ℕ → ℕ`, a
  `ZKProof enc A (fun n => (1 / 3) ^ (k n))` with perfect completeness, soundness `(1 / 3) ^ (k n)`
  against computationally unbounded stateful provers, and uniform `GenerableZeroKnowledge` only
  (#6044). Under `GMW.AdvicePRG enc generator length`, a premise novel to this library, it
  satisfies `ZKProof.AuxiliaryInputZeroKnowledge`
  (`PseudorandomGenerator.auxiliaryInputZeroKnowledge_zkProofOfReduction_of_advicePRG`).
* `Cslib.Crypto.PseudorandomGenerator.zkProofThreeSAT`: specialization to `ThreeSAT` at repetition
  schedule `k n := n + 1`, with soundness `(1 / 3) ^ (n + 1)` (`ZKProof.NegligibleSoundness`) and
  uniform `GenerableZeroKnowledge` only (#6044).
* `Cslib.Crypto.PseudorandomGenerator.levinZKProof`: for any NP relation `R` and Levin reduction
  `r : LevinReduction R ThreeSAT.npRelation`, a `ZKProof enc R.language (fun n => (1 / 3) ^ (k n))`
  with uniform `GenerableZeroKnowledge` only (#6044) whose honest prover uses `R`'s own witnesses
  (`isWitness a w := decide (R.IsWitness a w)`), satisfying `ZKProof.AuxiliaryInputZeroKnowledge`
  under `GMW.AdvicePRG`.
* `Cslib.Crypto.PseudorandomGenerator.exists_generableZKProof_of_mem_NP`,
  `Cslib.Crypto.PseudorandomGenerator.exists_generableZKProof_of_npRelation`,
  `Cslib.Crypto.OneWay.exists_generableZKProof_of_mem_NP`, and
  `Cslib.Crypto.OneWay.exists_generableZKProof_of_npRelation`: uniform existential endpoints at
  schedule `k n := n + 1` giving `ZKProof.NegligibleSoundness` and uniform
  `GenerableZeroKnowledge` only (#6044; not auxiliary-input GMW).
* `Cslib.Crypto.PseudorandomGenerator.exists_auxiliaryInputZKProof_of_mem_NP_of_advicePRG`,
  `Cslib.Crypto.PseudorandomGenerator.exists_auxiliaryInputZKProof_of_npRelation_of_advicePRG`:
  steps toward the auxiliary-input GMW theorem, adding `ZKProof.AuxiliaryInputZeroKnowledge` under
  `GMW.AdvicePRG`, a premise novel to this library. The library's GMW theorem,
  `Cslib.Crypto.NonuniformOneWay.exists_zkProof_of_mem_NP` in
  `CslibFrontier.Crypto.Computational.Nonuniform.ZeroKnowledge`, discharges the premise from a
  nonuniform one-way function.

## References

* [O. Goldreich, S. Micali, A. Wigderson, *Proofs that Yield Nothing But Their Validity, or All
  Languages in NP Have Zero-Knowledge Proof Systems*][GoldreichMicaliWigderson1991]
* [O. Goldreich, *Foundations of Cryptography* (1998 fragments, v2.03)][Goldreich1998Fragments],
  Definition 4.3.8 (pp. 151–152) and Theorem 4.4.10 (pp. 175–176).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Complexity Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Stateful next-message `ProbComp` realization of `GMW.gmwSeqProver`. -/
private noncomputable def gmwSeqProverStep (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (k : ℕ) (msg : List Bool)
    (state : Option (Bool × List GMW.ProverCoins)) :
    ProbComp (List Bool × Option (Bool × List GMW.ProverCoins)) :=
  if state.isNone then
    (fun coinsList =>
      let step := GMW.seqStep (GMW.honestReply1 generator m φ) (GMW.honestReply2 s φ)
        msg (false, coinsList)
      (step.1, some step.2)) <$> OracleComp.replicate k (GMW.sampleHonestCoins s φ w)
  else
    let step := GMW.seqStep (GMW.honestReply1 generator m φ) (GMW.honestReply2 s φ)
      msg (state.getD (false, []))
    pure (step.1, some step.2)

private theorem eval_gmwSeqProverStep (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (k : ℕ) (q : Unit × List Bool)
    (state : Option (Bool × List GMW.ProverCoins)) :
    ProbComp.eval (gmwSeqProverStep generator s m φ w k q.2 state) =
      (GMW.gmwSeqProver generator s m φ w k).respond q state := by
  cases state <;> simp [gmwSeqProverStep, GMW.gmwSeqProver]

/-- The honest sequential GMW prover `GMW.gmwSeqProver` admits a uniform strict-PPT stateful
next-message realization (`EfficientProver`). -/
theorem efficientProver_gmwSeqProver {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    EfficientProver enc (fun n a w =>
      GMW.gmwSeqProver generator (n + 7) (length (n + 7)) (f a) w (k n)) := by
  have _ := PRG.polyTime_length hg hlen
  have hsample : IsPPTOn (encInstanceAuxInput enc) (encList GMW.encProverCoins)
      (fun p : ℕ × α × List Bool =>
        OracleComp.replicate (k p.1) (GMW.sampleHonestCoins (p.1 + 7) (f p.2.1) p.2.2)) := by
    realize_ppt [encInstanceAuxInput]
  obtain ⟨c_s, d_s, hcoins_len⟩ := hsample.length_le
  have hseq_len (r1 r2 : GMW.ProverCoins → List Bool → List Bool) (msg : List Bool)
      (st : Bool × List GMW.ProverCoins) :
      (GMW.encSeqState (GMW.seqStep r1 r2 msg st).2).length ≤ (GMW.encSeqState st).length := by
    rcases st with ⟨_ | _, _ | ⟨_, _⟩⟩ <;> simp [GMW.seqStep, GMW.encSeqState]
  have hstep_ppt : IsPPTOn
      (encProverStepInput enc (encSilentOption GMW.encSeqState))
      (encProd encBits (encSilentOption GMW.encSeqState))
      (fun ⟨⟨n, a, w⟩, msg, state⟩ =>
        gmwSeqProverStep generator (n + 7) (length (n + 7)) (f a) w (k n) msg state) := by
    unfold gmwSeqProverStep
    refine IsPPTOn.cond (by fun_prop) ?_ (by fun_prop : ComputableInPolyTime _ _ _).isPPTOn
    exact (hsample.preprocess (ComputableInPolyTime.fst (encInstanceAuxInput enc) _)).map_with
      (by fun_prop)
  refine ⟨{
    State := Option (Bool × List GMW.ProverCoins)
    stateEncoding := encSilentOption GMW.encSeqState
    init := fun _ _ _ => none
    respond := fun n a w msg state =>
      gmwSeqProverStep generator (n + 7) (length (n + 7)) (f a) w (k n) msg state
    invariant := fun _ _ => True
    growth := fun p _ => 4 + c_s * ((encInstanceAuxInput enc p).length + 1) ^ d_s
    polyTime_init := ComputableInPolyTime.const (none : Option (Bool × List GMW.ProverCoins))
    isPPT_respond := hstep_ppt
    invariant_init := fun _ _ _ => trivial
    polyBounded_growth := by growth_poly
    preserve := fun n a w msg state _ res hres => ?_
    eval_interact := fun n a w prog => by
      rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
      simp only [eval_gmwSeqProverStep]; rfl }⟩
  cases state with
  | none =>
    simp only [gmwSeqProverStep, Option.isNone_none, ↓reduceIte] at hres
    supp_cases hres with ⟨coinsList, hcoins, rfl⟩
    have hst := hseq_len (GMW.honestReply1 generator (length (n + 7)) (f a))
      (GMW.honestReply2 (n + 7) (f a)) msg (false, coinsList)
    have hc := hcoins_len (n, a, w) coinsList hcoins
    exact ⟨trivial, by enc_len [GMW.encSeqState] at hst hc ⊢⟩
  | some st =>
    simp only [gmwSeqProverStep, Option.isNone_some, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte] at hres
    supp_cases hres
    have hst := hseq_len (GMW.honestReply1 generator (length (n + 7)) (f a))
      (GMW.honestReply2 (n + 7) (f a)) msg st
    exact ⟨trivial, by enc_len [GMW.encSeqState] at hst ⊢⟩

/-- Sequentially amplified masked-3SAT `ZKProof` builder via a Karp reduction to `ThreeSAT`, giving
uniform `GenerableZeroKnowledge` only (#6044; see `GenerableZeroKnowledge`) and soundness
`(1 / 3) ^ (k n)`. Given a pseudorandom generator with stretch at least `3 * m + 1`, a
polynomial-time reduction `f : α → CNF ℕ` from `A` to `ThreeSAT`, and a polynomial-time repetition
schedule `k : ℕ → ℕ`, this runs `k n` sequential sessions of the 3-copy masked-3SAT protocol. -/
noncomputable def PseudorandomGenerator.zkProofOfReduction
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (k n)) where
  verifier := GMW.gmwSeqVerifier generator length f k
  prover n a w := GMW.gmwSeqProver generator (n + 7) (length (n + 7)) (f a) w (k n)
  isWitness := (hG.singleZKProofOfReduction hstretch hf hred).isWitness
  polyTime_isWitness := (hG.singleZKProofOfReduction hstretch hf hred).polyTime_isWitness
  polyBalanced_isWitness := (hG.singleZKProofOfReduction hstretch hf hred).polyBalanced_isWitness
  mem_iff_exists_witness :=
    (hG.singleZKProofOfReduction hstretch hf hred).mem_iff_exists_witness
  isOraclePPT_verifier := GMW.isOraclePPTOn_gmwSeqVerifier hG.polyTime hG.length_eq hf hk
  efficient_prover := efficientProver_gmwSeqProver hG.polyTime hG.length_eq hf hk
  complete n a _ hw :=
    GMW.acceptProb_gmwSeqVerifier_gmwSeqProver hG.length_eq f k n a ((Bool.and_eq_true _ _).mp hw).2
  sound n a ha P :=
    GMW.acceptProb_gmwSeqVerifier_le hG.length_eq hstretch f k n a (mt (hred a).mpr ha) P
  zero_knowledge Vstar hV :=
    ⟨GMW.gmwSeqSimulator enc generator length f k Vstar,
      GMW.isPPTOn_gmwSeqSimulator hG.polyTime hG.length_eq hf hk hV,
      fun _ _ _ ha hw_comp hz hw_sat =>
        GMW.gmwSeqView_indistinguishable_gmwSeqSimulator hG hf hk hV ha hw_comp hz
          fun n => ((Bool.and_eq_true _ _).mp (hw_sat n)).2⟩

/-- When `∀ n, n ≤ k n`, `hG.zkProofOfReduction hstretch hf hred hk` has negligible soundness. -/
theorem PseudorandomGenerator.negligibleSoundness_zkProofOfReduction
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hk_ge : ∀ n, n ≤ k n) :
    (hG.zkProofOfReduction hstretch hf hred hk).NegligibleSoundness :=
  ZKProof.negligibleSoundness_one_third_pow _ hk_ge

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library. Under `GMW.AdvicePRG enc generator length`, the
sequentially amplified GMW proof system `hG.zkProofOfReduction hstretch hf hred hk` satisfies
general auxiliary-input zero knowledge (`ZKProof.AuxiliaryInputZeroKnowledge`). A nonuniform PRG
satisfies the premise (`NonuniformPRG.advicePRG`); the library's GMW theorem is
`NonuniformOneWay.exists_zkProof_of_mem_NP`. -/
theorem PseudorandomGenerator.auxiliaryInputZeroKnowledge_zkProofOfReduction_of_advicePRG
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hAdv : GMW.AdvicePRG enc generator length) :
    (hG.zkProofOfReduction hstretch hf hred hk).AuxiliaryInputZeroKnowledge := by
  intro Vstar hV
  exact ⟨GMW.gmwSeqSimulator enc generator length f k Vstar,
    GMW.isPPTOn_gmwSeqSimulator hG.polyTime hG.length_eq hf hk hV,
    fun _ _ _ _ ha hw hz hz' hw_sat _ hadv =>
      hAdv.gmwSeqView_negligible hf hk hV hadv ha hw hz hz'
        fun n => ((Bool.and_eq_true _ _).mp (hw_sat n)).2⟩

/-- Sequentially amplified masked-3SAT `ZKProof` builder for `ThreeSAT` at repetition schedule
`k n := n + 1`, giving uniform `GenerableZeroKnowledge` only (#6044; see `GenerableZeroKnowledge`)
and soundness bound `(1 / 3) ^ (n + 1)`. -/
noncomputable def PseudorandomGenerator.zkProofThreeSAT
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m) :
    ZKProof encCNF ThreeSAT (fun n => (1 / 3 : ENNReal) ^ (n + 1)) :=
  hG.zkProofOfReduction hstretch (by fun_prop) (fun _ => Iff.rfl) (by fun_prop)

/-- `hG.zkProofThreeSAT hstretch` has negligible soundness `(1 / 3) ^ (n + 1)`. -/
theorem PseudorandomGenerator.negligibleSoundness_zkProofThreeSAT
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m) :
    (hG.zkProofThreeSAT hstretch).NegligibleSoundness :=
  hG.negligibleSoundness_zkProofOfReduction hstretch (by fun_prop) (fun _ => Iff.rfl) (by fun_prop)
    Nat.le_succ

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library. Under `GMW.AdvicePRG encCNF generator length`,
`hG.zkProofThreeSAT hstretch` satisfies general auxiliary-input zero knowledge
(`ZKProof.AuxiliaryInputZeroKnowledge`). The library's GMW theorem is
`NonuniformOneWay.exists_zkProof_of_mem_NP`. -/
theorem PseudorandomGenerator.auxiliaryInputZeroKnowledge_zkProofThreeSAT_of_advicePRG
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (hAdv : GMW.AdvicePRG encCNF generator length) :
    (hG.zkProofThreeSAT hstretch).AuxiliaryInputZeroKnowledge :=
  hG.auxiliaryInputZeroKnowledge_zkProofOfReduction_of_advicePRG hstretch (by fun_prop)
    (fun _ => Iff.rfl) (by fun_prop) hAdv

/-- Sequentially amplified masked-3SAT `ZKProof` builder for an NP relation `R` with uniform
`GenerableZeroKnowledge` only (#6044; see `GenerableZeroKnowledge`) and soundness `(1 / 3) ^ (k n)`.
Given a pseudorandom generator with stretch at least `3 * m + 1`, a Levin reduction `r` from `R` to
`ThreeSAT.npRelation`, and a polynomial-time repetition schedule `k : ℕ → ℕ`, this is
`zkProofOfReduction` for the instance map of `r` with witnesses changed by
`ZKProof.withRelationWitness`: the honest prover maps an `R`-witness `w` to
`r.forwardWitness (a, w)` and the bundled witness check is `decide (R.IsWitness a w)`. -/
noncomputable def PseudorandomGenerator.levinZKProof
    {α : Type} {enc : α ↪ List Bool} {R : NPRelation enc}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ZKProof enc R.language (fun n => (1 / 3 : ENNReal) ^ (k n)) :=
  (hG.zkProofOfReduction hstretch r.computableInPolyTime_toFun r.mem_language_iff_mem_threeSAT
      hk).withRelationWitness r
    fun a w h => by
      have h' := r.isWitness_forwardWitness a w h
      simpa only [PseudorandomGenerator.zkProofOfReduction,
        PseudorandomGenerator.singleZKProofOfReduction, Bool.and_eq_true, decide_eq_true_eq,
        ThreeSAT.npRelation, NPRelation.isWitness_iff, Polynomial.eval_X] using h'

/-- The bundled witness check of `levinZKProof` is the NP relation `R.IsWitness` itself. -/
@[simp]
theorem PseudorandomGenerator.isWitness_levinZKProof
    {α : Type} {enc : α ↪ List Bool} {R : NPRelation enc}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (a : α) (w : List Bool) :
    (hG.levinZKProof hstretch r hk).isWitness a w = true ↔ R.IsWitness a w :=
  ZKProof.isWitness_withRelationWitness _ _ _ a w

/-- When `∀ n, n ≤ k n`, `hG.levinZKProof hstretch r hk` has negligible soundness. -/
theorem PseudorandomGenerator.negligibleSoundness_levinZKProof
    {α : Type} {enc : α ↪ List Bool} {R : NPRelation enc}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hk_ge : ∀ n, n ≤ k n) :
    (hG.levinZKProof hstretch r hk).NegligibleSoundness :=
  ZKProof.negligibleSoundness_one_third_pow _ hk_ge

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library. Under `GMW.AdvicePRG enc generator length`,
`hG.levinZKProof hstretch r hk` satisfies general auxiliary-input zero knowledge
(`ZKProof.AuxiliaryInputZeroKnowledge`). The library's GMW theorem for NP relations is
`NonuniformOneWay.exists_zkProof_of_npRelation`. -/
theorem PseudorandomGenerator.auxiliaryInputZeroKnowledge_levinZKProof_of_advicePRG
    {α : Type} {enc : α ↪ List Bool} {R : NPRelation enc}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hAdv : GMW.AdvicePRG enc generator length) :
    (hG.levinZKProof hstretch r hk).AuxiliaryInputZeroKnowledge :=
  (hG.auxiliaryInputZeroKnowledge_zkProofOfReduction_of_advicePRG hstretch
    r.computableInPolyTime_toFun r.mem_language_iff_mem_threeSAT hk hAdv).withRelationWitness r _

/-- Existence of a `ZKProof` with uniform `GenerableZeroKnowledge` only (#6044; see
`GenerableZeroKnowledge` — not Goldreich's auxiliary-input GMW theorem of [Goldreich1998Fragments],
Definition 4.3.8 and Theorem 4.4.10, proved under nonuniform one-way functions in
`NonuniformOneWay.exists_zkProof_of_mem_NP`) and negligible soundness `(1 / 3) ^ (n + 1)` against
unbounded provers for every language `A ∈ NP enc`, from any uniform pseudorandom generator with
stretch at least `3 * m + 1`. -/
theorem PseudorandomGenerator.exists_generableZKProof_of_mem_NP
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (hA : A ∈ NP enc) :
    ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness := by
  obtain ⟨f, hf, hred⟩ := ThreeSAT_npHard enc A hA
  exact ⟨hG.zkProofOfReduction hstretch hf hred (by fun_prop),
    hG.negligibleSoundness_zkProofOfReduction hstretch hf hred (by fun_prop) Nat.le_succ⟩

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library, where the theorem assumes a nonuniform one-way
function. Given a pseudorandom generator with stretch at least `3 * m + 1` satisfying
`GMW.AdvicePRG enc generator length`, every language `A ∈ NP enc` has a computational
zero-knowledge interactive proof system with negligible soundness `(1 / 3) ^ (n + 1)` and general
auxiliary-input zero knowledge (`ZKProof.AuxiliaryInputZeroKnowledge`). The library's GMW theorem,
`NonuniformOneWay.exists_zkProof_of_mem_NP`, applies this step to a nonuniform PRG through
`NonuniformPRG.advicePRG`. -/
theorem PseudorandomGenerator.exists_auxiliaryInputZKProof_of_mem_NP_of_advicePRG
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (hAdv : GMW.AdvicePRG enc generator length)
    (hA : A ∈ NP enc) :
    ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness ∧ zk.AuxiliaryInputZeroKnowledge := by
  obtain ⟨f, hf, hred⟩ := ThreeSAT_npHard enc A hA
  exact ⟨hG.zkProofOfReduction hstretch hf hred (by fun_prop),
    hG.negligibleSoundness_zkProofOfReduction hstretch hf hred (by fun_prop) Nat.le_succ,
    hG.auxiliaryInputZeroKnowledge_zkProofOfReduction_of_advicePRG hstretch hf hred (by fun_prop)
      hAdv⟩

/-- Existence of a `ZKProof` for any NP relation `R` with uniform `GenerableZeroKnowledge` only
(#6044; see `GenerableZeroKnowledge` — not Goldreich's auxiliary-input GMW theorem of
[Goldreich1998Fragments], Definition 4.3.8 and Theorem 4.4.10, proved under nonuniform one-way
functions in `NonuniformOneWay.exists_zkProof_of_npRelation`), negligible soundness
`(1 / 3) ^ (n + 1)`, and honest prover using `R`'s own witnesses, from any uniform pseudorandom
generator with stretch at least `3 * m + 1`. -/
theorem PseudorandomGenerator.exists_generableZKProof_of_npRelation
    {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (R : NPRelation enc) :
    ∃ zk : ZKProof enc R.language (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      (∀ a w, zk.isWitness a w = true ↔ R.IsWitness a w) ∧ zk.NegligibleSoundness := by
  let ⟨r⟩ := CookLevin.ThreeSAT_levinHard enc R
  exact ⟨hG.levinZKProof hstretch r (by fun_prop),
    hG.isWitness_levinZKProof hstretch r (by fun_prop),
    hG.negligibleSoundness_levinZKProof hstretch r (by fun_prop) Nat.le_succ⟩

/-- A step toward the Goldreich–Micali–Wigderson theorem for NP relations, not that theorem: it
rests on `GMW.AdvicePRG`, a premise novel to this library, where the theorem assumes a nonuniform
one-way function. Given a pseudorandom generator with stretch at least `3 * m + 1` satisfying
`GMW.AdvicePRG enc generator length`, every NP relation `R` has a computational zero-knowledge
interactive proof system with negligible soundness `(1 / 3) ^ (n + 1)` and general auxiliary-input
zero knowledge whose honest prover uses `R`'s own witnesses. The library's GMW theorem for
relations, `NonuniformOneWay.exists_zkProof_of_npRelation`, applies this step to a nonuniform PRG
through `NonuniformPRG.advicePRG`. -/
theorem PseudorandomGenerator.exists_auxiliaryInputZKProof_of_npRelation_of_advicePRG
    {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (hAdv : GMW.AdvicePRG enc generator length)
    (R : NPRelation enc) :
    ∃ zk : ZKProof enc R.language (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      (∀ a w, zk.isWitness a w = true ↔ R.IsWitness a w) ∧
      zk.NegligibleSoundness ∧ zk.AuxiliaryInputZeroKnowledge := by
  let ⟨r⟩ := CookLevin.ThreeSAT_levinHard enc R
  exact ⟨hG.levinZKProof hstretch r (by fun_prop),
    hG.isWitness_levinZKProof hstretch r (by fun_prop),
    hG.negligibleSoundness_levinZKProof hstretch r (by fun_prop) Nat.le_succ,
    hG.auxiliaryInputZeroKnowledge_levinZKProof_of_advicePRG hstretch r (by fun_prop) hAdv⟩

/-- Existence of a `ZKProof` with uniform `GenerableZeroKnowledge` only (#6044; see
`GenerableZeroKnowledge` — not Goldreich's auxiliary-input GMW theorem of [Goldreich1998Fragments],
Definition 4.3.8 and Theorem 4.4.10, proved under nonuniform one-way functions in
`NonuniformOneWay.exists_zkProof_of_mem_NP`) and negligible soundness `(1 / 3) ^ (n + 1)` against
unbounded provers for every language `A ∈ NP enc`, from any uniform one-way function. -/
theorem OneWay.exists_generableZKProof_of_mem_NP
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {f : List Bool → List Bool} (hf : OneWay f) (hA : A ∈ NP enc) :
    ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      zk.NegligibleSoundness := by
  obtain ⟨_, hG⟩ := hf.exists_pseudorandomGenerator_three_mul
  exact hG.exists_generableZKProof_of_mem_NP (fun _ => le_rfl) hA

/-- Existence of a `ZKProof` for any NP relation `R` with uniform `GenerableZeroKnowledge` only
(#6044; see `GenerableZeroKnowledge` — not Goldreich's auxiliary-input GMW theorem of
[Goldreich1998Fragments], Definition 4.3.8 and Theorem 4.4.10, proved under nonuniform one-way
functions in `NonuniformOneWay.exists_zkProof_of_npRelation`), negligible soundness
`(1 / 3) ^ (n + 1)`, and honest prover using `R`'s own witnesses, from any uniform one-way
function. -/
theorem OneWay.exists_generableZKProof_of_npRelation
    {α : Type} {enc : α ↪ List Bool}
    {f : List Bool → List Bool} (hf : OneWay f) (R : NPRelation enc) :
    ∃ zk : ZKProof enc R.language (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      (∀ a w, zk.isWitness a w = true ↔ R.IsWitness a w) ∧ zk.NegligibleSoundness := by
  obtain ⟨_, hG⟩ := hf.exists_pseudorandomGenerator_three_mul
  exact hG.exists_generableZKProof_of_npRelation (fun _ => le_rfl) R

end Cslib.Crypto
