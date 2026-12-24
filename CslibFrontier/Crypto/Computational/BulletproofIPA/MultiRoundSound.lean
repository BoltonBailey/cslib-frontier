/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.ForkCommon
public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.TreeExtract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Round Computational Soundness and Constant-Round Extraction for Bulletproofs IPA

This module lifts `PrimeOrderGroupFamily.ipaExtractTreeWord`
(`CslibFrontier/Crypto/Computational/BulletproofIPA/Scheme/TreeExtract.lean`) to computational
security under `PrimeOrderGroupFamily.DiscreteLog` and `ControlProfile`, and formalizes
interactive `k₀`-round provers with recursive `4 ^ k₀` tree-forking extraction.

* **Transcript-tree soundness (`IPATreeAdversary`)**: for `n ↦ 2 ^ k n` in unary poly-time,
  extracting a `DLRelation` reduces to `vectorRelationGame` and `DiscreteLog` in strict PPT
  (`DiscreteLog.negligible_ipaTreeSoundGame`, `ipaTreeSound_succWithin_of_control`,
  `DiscreteLog.succProbability_ipaTreeAcceptGame_le`).
* **Interactive `4 ^ k₀` extraction (`IPAKProver`, `ipaKTreeExtract`)**: for constant `k₀`,
  `4`-ary rewinding constructs a `4 ^ k₀`-leaf tree in strict PPT (`isPPTOn_ipaKTreeExtract`),
  yielding `(accProb) ^ (4 ^ k₀) ≤ extractSucc + ν n` (`pow_succProbability_ipaKAcceptGame_le`,
  `DiscreteLog.succProbability_ipaKAcceptGame_pow_le`), instantiated by `honestIPAKProver`
  (`honestIPAKProver_completeness`, `DiscreteLog.honestIPAKProver_extractSucc_ge`) and sharp at
  `q ≤ 7` (`ipaKExtractSuccGame_eq_zero_of_order_le_seven`). For `k = O(log n)`, see
  `Protocols.BulletproofIPA.Concrete`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Protocols.BulletproofIPA Cslib.Encoding Cslib.Probability
  Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Multi-round transcript-tree soundness (`2 ^ k n` generators) -/

/-- Word-level output of a multi-round IPA transcript-tree adversary: the encoded commitment target
`target` together with the encoded 4-ary transcript tree `tree`. -/
structure IPATreeTranscriptWord where
  /-- Encoded group element target `P`. -/
  target : List Bool
  /-- Encoded multi-round 4-ary transcript tree. -/
  tree : IPATreeWord deriving DecidableEq

/-- Bit-string encoding of `IPATreeTranscriptWord`. -/
enc_structure encIPATreeTranscriptWord : IPATreeTranscriptWord where
  target : encBits,
  tree : encIPATreeWord

section TranscriptTreeSoundness

variable (F : PrimeOrderGroupFamily)

/-- Word-level multi-round transcript-tree adversary taking `(n, d, gw)` to an
`IPATreeTranscriptWord`. -/
abbrev IPATreeAdversary : Type := ℕ → F.Desc × IPAGensWord → ProbComp IPATreeTranscriptWord

/-- Input encoding `(n, d, gw)` passed to an `IPATreeAdversary`. -/
abbrev encIPATreeChallengeInput : (ℕ × F.Desc × IPAGensWord) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encIPAGensWord)

/-- Uniform strict PPT certificate for a multi-round `IPATreeAdversary`. -/
@[expose] def IPATreeAdversary.IsPPT (A : F.IPATreeAdversary) : Prop :=
  IsPPTOn F.encIPATreeChallengeInput encIPATreeTranscriptWord fun p => A p.1 p.2

/-- Finite-control `ControlProfile` admissibility for a multi-round `IPATreeAdversary`. -/
abbrev WithinIPATreeControl (n : ℕ) (B : ControlProfile) (A : F.IPATreeAdversary) : Prop :=
  WithinControlProfile F.encIPATreeChallengeInput encIPATreeTranscriptWord n B fun p => A p.1 p.2

/-- Acceptance predicate for a word-level depth-`k` transcript tree against encoded generators `gw`:
there exist matching `gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)`, target `P`, and
an accepting `k`-level tree `t` encoding `(gw, out.target, out.tree)`. -/
@[expose] def ipaTreeAcceptProp (d : F.Desc) (k : ℕ) (gw : IPAGensWord)
    (out : IPATreeTranscriptWord) : Prop :=
  ∃ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k),
    gens.toWord F d = gw ∧ F.encode d P = out.target ∧ t.toWord F d = out.tree ∧ t.Accepts gens P

/-- Witness-extraction success predicate for `out` under generators `gw`: `ipaTreeAcceptProp` holds
and `F.ipaExtractTreeWord d out.tree` returns a valid opening `w` for `P = ipaCommit gens w`. -/
@[expose] def ipaTreeWitnessProp (d : F.Desc) (k : ℕ) (gw : IPAGensWord)
    (out : IPATreeTranscriptWord) : Prop :=
  ∃ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k) (w : IPAWitness (ZMod (F.order d)) (2 ^ k)),
    gens.toWord F d = gw ∧ F.encode d P = out.target ∧ t.toWord F d = out.tree ∧ t.Accepts gens P ∧
      F.ipaExtractTreeWord d out.tree = IPAExtractResultWord.witness w.toWord ∧ ipaCommit gens w = P

/-- Multi-round transcript-tree acceptance game for `A` on `2 ^ (k n)` sampled generators. -/
noncomputable def ipaTreeAcceptGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPATreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← (F.ipaSampleGensWord n d (2 ^ k n)).eval
  let out ← (A n (d, gw)).eval
  return open Classical in decide (F.ipaTreeAcceptProp d (k n) gw out)

/-- Multi-round transcript-tree soundness game: `A` produces an accepting `2 ^ (k n)` tree from
which `ipaExtractTreeWord` extracts a nontrivial discrete-logarithm relation. -/
noncomputable def ipaTreeSoundGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPATreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← (F.ipaSampleGensWord n d (2 ^ k n)).eval
  let out ← (A n (d, gw)).eval
  return open Classical in decide (F.ipaTreeAcceptProp d (k n) gw out ∧
    ∃ relWord, F.ipaExtractTreeWord d out.tree = IPAExtractResultWord.relation relWord)

/-- Multi-round transcript-tree witness game: `A` produces an accepting `2 ^ (k n)` tree from
which `ipaExtractTreeWord` succeeds in extracting a valid commitment witness `w`. -/
noncomputable def ipaTreeWitnessGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPATreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← (F.ipaSampleGensWord n d (2 ^ k n)).eval
  let out ← (A n (d, gw)).eval
  return open Classical in decide (F.ipaTreeWitnessProp d (k n) gw out)

/-- Vector-relation adversary built from a multi-round `IPATreeAdversary`: repacks the `2 * 2^k + 1`
group elements as `IPAGensWord`, invokes `A`, and converts any extracted `.relation` into a
`VectorRelWord`. -/
@[expose] def ipaTreeToVectorRelAdversary (k : ℕ → ℕ) (A : F.IPATreeAdversary)
    (n : ℕ) (input : F.Desc × List (List Bool)) : ProbComp VectorRelWord := do
  let out ← A n (input.1, ipaGensFromList (2 ^ k n) input.2)
  return ipaDecompWordToVectorRel
    ((F.ipaExtractTreeWord input.1 out.tree).relation?.getD ⟨[], [], 0⟩)

private theorem computableInPolyTime_ipaTreeVecLen {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime (fun n => 2 * 2 ^ k n + 1) encUnary encUnary := by
  have _ := hk
  realize_ppt

/-- `ipaTreeToVectorRelAdversary k A` is uniform strict PPT whenever `2 ^ k n` is computable in
unary polynomial time and `A` is uniform strict PPT. -/
theorem isPPT_ipaTreeToVectorRelAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPATreeAdversary} (hA : A.IsPPT) :
    VectorRelAdversary.IsPPT (F.ipaTreeToVectorRelAdversary k A) := by
  dsimp only [VectorRelAdversary.IsPPT]
  have _ := hk
  have _ : IsPPTOn F.encIPATreeChallengeInput encIPATreeTranscriptWord fun p => A p.1 p.2 := hA
  have _ : ComputableInPolyTime (fun p : (ℕ × F.Desc × List (List Bool)) × IPATreeTranscriptWord =>
      (F.ipaExtractTreeWord p.1.2.1 p.2.tree).relation?.getD ⟨[], [], 0⟩)
      (encProd F.encVectorChallengeInput encIPATreeTranscriptWord) encIPABasisDecompWord := by
    have _ := F.computableInPolyTime_ipaExtractTreeWord
      (enc := encProd F.encVectorChallengeInput encIPATreeTranscriptWord)
      (d := fun p => p.1.2.1) (tree := fun p => p.2.tree) (by realize_ppt) (by realize_ppt)
    realize_ppt
  realize_ppt [ipaTreeToVectorRelAdversary, ipaGensFromList, ipaDecompWordToVectorRel]

section ControlProfileReduction

/-- Finite-control profile lifted from `WithinIPATreeControl` across `ipaTreeToVectorRelAdversary`
and `vectorRelationToDLAdversary` with reduction overheads `(k₁, s₁, c₁, d₁)` and
`(k₂, s₂, c₂, d₂)`. -/
@[expose] def ipaTreeToDLControlProfile (k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ)
    (B : ControlProfile) : ControlProfile :=
  vectorRelControlProfile k₂ s₂ c₂ d₂ (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)

/-- Polynomial closure of `ipaTreeToDLControlProfile`. -/
theorem polynomiallyBounded_ipaTreeToDLControlProfile {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ}
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (ipaTreeToDLControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B).profile :=
  polynomiallyBounded_vectorRelControlSteps (polynomiallyBounded_keepPrepPostSteps hB)

private theorem exists_withinControlProfile_ipaTreeToVectorRel {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ ∀ (n : ℕ) (B : ControlProfile) (A : F.IPATreeAdversary),
        F.WithinIPATreeControl n B A →
        F.WithinVectorRelControl n (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)
          (F.ipaTreeToVectorRelAdversary k A) := by
  have _ := hk
  have hprep : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List (List Bool) => (p.1, p.2.1, ipaGensFromList (2 ^ k p.1) p.2.2))
      F.encVectorChallengeInput F.encIPATreeChallengeInput := by realize_ppt [ipaGensFromList]
  have hpost : ComputableInPolyTime (fun p : F.Desc × IPATreeTranscriptWord =>
        ipaDecompWordToVectorRel ((F.ipaExtractTreeWord p.1 p.2.tree).relation?.getD ⟨[], [], 0⟩))
      (encProd F.encDesc encIPATreeTranscriptWord) encVectorRelWord := by
    have _ := F.computableInPolyTime_ipaExtractTreeWord
      (enc := encProd F.encDesc encIPATreeTranscriptWord)
      (d := fun p => p.1) (tree := fun p => p.2.tree) (by realize_ppt) (by realize_ppt)
    realize_ppt [ipaDecompWordToVectorRel]
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hlens⟩ :=
    exists_withinControlProfile_keepPrepPost
      (show ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
        F.encVectorChallengeInput F.encDesc by realize_ppt) hprep hpost
  exact ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, fun n B A hA =>
    (hlens n B (fun q => A q.1 q.2) hA).congr fun p => by
      simp [ipaTreeToVectorRelAdversary, ProbComp.eval_map]⟩

end ControlProfileReduction

/-- Pointwise soundness bound: `ipaTreeSoundGame` success probability is at most
`vectorRelationGame` success probability for `ipaTreeToVectorRelAdversary`. -/
theorem ipaTreeSoundGame_le_vectorRelationGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPATreeAdversary) (n : ℕ) : Game.succProbability (F.ipaTreeSoundGame setup k A n) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ k n + 1)
        (F.ipaTreeToVectorRelAdversary k A) n) := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  dsimp only [ipaTreeSoundGame, vectorRelationGame, ipaTreeToVectorRelAdversary]
  simp only [eval_ipaSampleGensWord, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_map, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun vec hvec => ?_
  obtain ⟨gensVec, rfl⟩ := F.mem_support_vectorSampleGensWord n d (2 * 2 ^ k n + 1) hvec
  rw [PMF.bind_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  rw [PMF.pure_bind, PMF.pure_apply, PMF.pure_apply]
  simp only [true_eq_decide_iff]
  let gw := ipaGensFromList (2 ^ k n) (List.ofFn fun j => F.encode d (gensVec j))
  by_cases hL : F.ipaTreeAcceptProp d (k n) gw out ∧
      ∃ relWord, F.ipaExtractTreeWord d out.tree = IPAExtractResultWord.relation relWord
  · have ⟨⟨gens, P, t, hgw, hP, ht, hacc⟩, relWord, hext⟩ := hL
    have hgensEq : F.ipaGensOfVec d (2 ^ k n) gensVec = gens := F.toWord_injective d (2 ^ k n)
      ((F.ipaGensFromList_ofFn d (2 ^ k n) gensVec).symm.trans hgw.symm)
    have hR : ∃ gens' : Fin (2 * 2 ^ k n + 1) → F.Carrier d,
        (List.ofFn fun j => F.encode d (gens' j)) = (List.ofFn fun j => F.encode d (gensVec j)) ∧
        F.IsVectorRelation d gens' (ipaDecompWordToVectorRel
          ((F.ipaExtractTreeWord d out.tree).relation?.getD ⟨[], [], 0⟩)) := by
      rw [show (F.ipaExtractTreeWord d out.tree).relation?.getD ⟨[], [], 0⟩ = relWord by
        simp [hext, IPAExtractResultWord.relation?]]
      obtain ⟨rel, hrel⟩ := F.ipaExtractTreeWord_relation_spec d t gens P hacc (ht.symm ▸ hext)
      exact ⟨gensVec, rfl, F.isVectorRelation_ipaDecompWordToVectorRel d (2 ^ k n) gensVec
        (rel := hgensEq ▸ rel) (by
          subst hgensEq
          exact hrel)⟩
    simp only [gw] at hL
    simp only [hL, hR, and_self, ↓reduceIte, le_rfl]
  · simp only [gw] at hL
    simp only [hL, ↓reduceIte, zero_le]

/-- Pointwise acceptance decomposition: every accepting `2 ^ (k n)` transcript tree either yields
a valid extracted witness (`ipaTreeWitnessGame`) or a nontrivial relation (`ipaTreeSoundGame`). -/
theorem succProbability_ipaTreeAcceptGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPATreeAdversary) (n : ℕ) : Game.succProbability (F.ipaTreeAcceptGame setup k A n) ≤
      Game.succProbability (F.ipaTreeWitnessGame setup k A n) +
        Game.succProbability (F.ipaTreeSoundGame setup k A n) := by
  classical
  refine Game.succProbability_bind_le_add_on_support (setup n) fun d _ =>
    Game.succProbability_bind_le_add_on_support ((F.ipaSampleGensWord n d (2 ^ k n)).eval)
      fun gw _ => Game.succProbability_bind_le_add_on_support ((A n (d, gw)).eval) fun out _ => ?_
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  simp only [PMF.monad_pure_eq_pure, PMF.pure_apply, true_eq_decide_iff]
  by_cases hL : F.ipaTreeAcceptProp d (k n) gw out
  · have ⟨gens, P, t, hgw, hP, ht, hacc⟩ := hL
    cases hext : F.ipaExtractTreeWord d out.tree with
    | relation relWord =>
      have hex : ∃ rw, IPAExtractResultWord.relation relWord = IPAExtractResultWord.relation rw :=
        ⟨relWord, rfl⟩
      simp only [hL, hex, and_self, ↓reduceIte]
      exact (le_self_add : (1 : ℝ≥0∞) ≤ _).trans_eq (add_comm _ _)
    | witness wWord =>
      obtain ⟨w, hwWord, hwCom⟩ :=
        F.ipaExtractTreeWord_witness_spec d t gens P hacc (ht.symm ▸ hext)
      have hW : F.ipaTreeWitnessProp d (k n) gw out :=
        ⟨gens, P, t, w, hgw, hP, ht, hacc, hwWord ▸ hext, hwCom⟩
      simp only [hL, hW, ↓reduceIte]
      exact le_self_add
  · simp only [hL, ↓reduceIte, zero_le]

/-- **Concrete finite-control multi-round soundness**: there exist reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` depending only on `(F, k)` (independent of `setup`, `ε_dl`,
`hdl`, `m`, `n`, `B`, and `A`) such that any `DiscreteLog` bound `ε_dl` within
`WithinDiscreteLogControl` yields a finite-control soundness bound on `ipaTreeSoundGame` with the
explicit profile shape `ipaTreeToDLControlProfile` and additive slack
`1 / m n + 3 * (2 * 2 ^ k n + 1) / 2 ^ n`. -/
theorem ipaTreeSound_succWithin_of_control {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε_dl : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε_dl →
        ∀ {m : ℕ → ℕ}, (∀ n, 0 < m n) → (∀ n, ∀ desc ∈ (setup n).support, m n ≤ F.order desc) →
        Game.SuccWithin (F.ipaTreeSoundGame setup k) (WithinIPATreeControl F) fun n B =>
          ε_dl n (ipaTreeToDLControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) +
            1 / (m n : ℝ≥0) + 3 * (2 * 2 ^ k n + 1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hvec⟩ := F.exists_withinControlProfile_ipaTreeToVectorRel hk
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hdlVec⟩ :=
    F.succWithin_vectorRelationGame_of_discreteLog_controlWithin
      (computableInPolyTime_ipaTreeVecLen hk)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun setup ε_dl hdl m hm0 hm n B A hA => ?_⟩
  simpa [ipaTreeToDLControlProfile, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (F.ipaTreeSoundGame_le_vectorRelationGame setup k A n).trans
      (hdlVec setup hdl hm0 hm n _ _ (hvec n B A hA))

/-- **Asymptotic multi-round transcript-tree soundness under `DiscreteLog`**: when `n ↦ 2 ^ k n`
is computable in unary polynomial time, every uniform strict-PPT `IPATreeAdversary` succeeds in
`ipaTreeSoundGame` with negligible probability. -/
theorem DiscreteLog.negligible_ipaTreeSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPATreeAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaTreeSoundGame setup k A n) := by
  have _ := hDL.negligible_vectorRelationGame (computableInPolyTime_ipaTreeVecLen hk)
    (F.isPPT_ipaTreeToVectorRelAdversary hk hA)
  negligible using fun n =>
    NNReal.coe_le_coe.mpr (F.ipaTreeSoundGame_le_vectorRelationGame setup k A n)

/-- **Asymptotic multi-round transcript-tree extraction under `DiscreteLog`**: acceptance
probability is bounded by extracted witness probability plus a negligible slack `ν`. -/
theorem DiscreteLog.succProbability_ipaTreeAcceptGame_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPATreeAdversary} (hA : A.IsPPT) : ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      Game.succProbability (F.ipaTreeAcceptGame setup k A n) ≤
        Game.succProbability (F.ipaTreeWitnessGame setup k A n) + ν n :=
  ⟨fun n => Game.succProbability (F.ipaTreeSoundGame setup k A n),
    DiscreteLog.negligible_ipaTreeSoundGame hDL hk hA,
    fun n => F.succProbability_ipaTreeAcceptGame_le setup k A n⟩

end TranscriptTreeSoundness

/-! ### Constant-round interactive prover and recursive `4 ^ k₀` PPT tree-forking extractor -/

/-- Commitment and initial prover state emitted by an interactive `k₀`-round IPA prover. -/
structure IPAKCommitWord where
  /-- Encoded group element commitment `P`. -/
  target : List Bool
  /-- Encoded prover state passed into round 1. -/
  state : List Bool deriving DecidableEq

/-- Bit-string encoding of `IPAKCommitWord`. -/
enc_structure encIPAKCommitWord : IPAKCommitWord where
  target : encBits,
  state : encBits

/-- Single-round cross-term message `(L, R)` together with pre-challenge prover state. -/
structure IPAKRoundMsgWord where
  /-- Encoded cross-term commitments `(L, R)`. -/
  round : IPARoundWord
  /-- Encoded prover state before receiving the verifier challenge. -/
  state : List Bool deriving DecidableEq

/-- Bit-string encoding of `IPAKRoundMsgWord`. -/
enc_structure encIPAKRoundMsgWord : IPAKRoundMsgWord where
  round : encIPARoundWord,
  state : encBits

/-- Target and witness extracted from a constant-round interactive IPA prover. -/
structure IPAKExtractOutputWord where
  /-- Encoded group element target `P`. -/
  target : List Bool
  /-- Extracted final witness word `(a₀, b₀)`. -/
  witness : IPAWitnessWord deriving DecidableEq

/-- Bit-string encoding of `IPAKExtractOutputWord`. -/
enc_structure encIPAKExtractOutputWord : IPAKExtractOutputWord where
  target : encBits,
  witness : encIPAWitnessWord

section InteractiveKRoundProver

variable (F : PrimeOrderGroupFamily)

/-- Interactive word-level `k₀`-round Bulletproofs IPA prover (`commit`, `roundMsg`, `nextState`,
`finish`). -/
structure IPAKProver where
  /-- Initial commitment and state from `(n, d, gw)`. -/
  commit : ℕ → F.Desc × IPAGensWord → ProbComp IPAKCommitWord
  /-- Round cross-terms `(L, R)` and pre-challenge state from `(n, d, st)`. -/
  roundMsg : ℕ → F.Desc × List Bool → ProbComp IPAKRoundMsgWord
  /-- State update from `(n, d, st', x)`. -/
  nextState : ℕ → F.Desc × List Bool × ℕ → ProbComp (List Bool)
  /-- Final depth-`0` witness `(a₀, b₀)` from `(n, d, st)`. -/
  finish : ℕ → F.Desc × List Bool → ProbComp IPAWitnessWord

/-- Uniform strict PPT certificate for all four stages of an `IPAKProver`. -/
@[expose] def IPAKProver.IsPPT {F : PrimeOrderGroupFamily} (P : F.IPAKProver) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAKCommitWord
      (fun p => P.commit p.1 p.2) ∧
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encIPAKRoundMsgWord
      (fun p => P.roundMsg p.1 p.2) ∧
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encNat))) encBits
      (fun p => P.nextState p.1 p.2) ∧
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encIPAWitnessWord
      (fun p => P.finish p.1 p.2)

private noncomputable def ofWord? {α β : Type*} (f : α → β) : β → Option α :=
  Function.extend f Option.some fun _ => none

private theorem ofWord?_eq_some_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (w : β) (a : α) : ofWord? f w = some a ↔ f a = w := by
  refine ⟨fun h => ?_, fun h => h ▸ hf.extend_apply Option.some (fun _ => none) a⟩
  by_cases hex : ∃ a', f a' = w
  · obtain ⟨a', rfl⟩ := hex
    rw [ofWord?, hf.extend_apply] at h
    cases h; rfl
  · rw [ofWord?, Function.extend_apply' Option.some (fun _ => none) w hex] at h
    cases h

private noncomputable def gensOfWord? (d : F.Desc) (m : ℕ) (gw : IPAGensWord) :
    Option (IPAGens (ZMod (F.order d)) (F.Carrier d) m) := ofWord? (IPAGens.toWord F d) gw

private noncomputable def carrierOfWord? (d : F.Desc) (w : List Bool) : Option (F.Carrier d) :=
  ofWord? (F.encode d) w

private noncomputable def roundOfWord? (d : F.Desc) (rw : IPARoundWord) :
    Option (IPARound (F.Carrier d)) := ofWord? (IPARound.toWord F d) rw

private theorem ipaRound_toWord_injective (d : F.Desc) :
    Function.Injective (IPARound.toWord F d) := by
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  exact congrArg₂ IPARound.mk (F.encode_injective d (congrArg IPARoundWord.leftCommit h))
    (F.encode_injective d (congrArg IPARoundWord.rightCommit h))

private theorem carrierOfWord?_eq_some_iff (d : F.Desc) (w : List Bool) (P : F.Carrier d) :
    F.carrierOfWord? d w = some P ↔ F.encode d P = w :=
  ofWord?_eq_some_iff (F.encode_injective d) w P

private theorem gensOfWord?_eq_some_iff (d : F.Desc) (m : ℕ) (gw : IPAGensWord)
    (g : IPAGens (ZMod (F.order d)) (F.Carrier d) m) :
    F.gensOfWord? d m gw = some g ↔ g.toWord F d = gw :=
  ofWord?_eq_some_iff (fun _ _ h => F.toWord_injective d m h) gw g

private theorem roundOfWord?_eq_some_iff (d : F.Desc) (rw : IPARoundWord)
    (r : IPARound (F.Carrier d)) :
    F.roundOfWord? d rw = some r ↔ r.toWord F d = rw :=
  ofWord?_eq_some_iff (F.ipaRound_toWord_injective d) rw r

private noncomputable def ipaKRunPMF (P : F.IPAKProver) (n : ℕ) (d : F.Desc) :
    (r : ℕ) → IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r) →
      F.Carrier d → List Bool → PMF Bool
  | 0, gens, target, st => do
    let wWord ← (P.finish n (d, st)).eval
    return open Classical in decide
      (∃ w : IPAWitness (ZMod (F.order d)) (2 ^ 0), w.toWord = wWord ∧ ipaCommit gens w = target)
  | r + 1, gens, target, st => do
    let msg ← (P.roundMsg n (d, st)).eval
    let x ← Probability.PMF.uniformOfFintype (ZMod (F.order d))ˣ
    let stNext ← (P.nextState n (d, msg.state, (x : ZMod (F.order d)).val)).eval
    match F.roundOfWord? d msg.round with
    | none => return false
    | some round =>
      ipaKRunPMF P n d r (ipaFoldGenerators gens x) (ipaFoldTarget target round x) stNext

/-- Acceptance game for an interactive `k₀`-round `IPAKProver` over `2 ^ k₀` sampled generators. -/
noncomputable def ipaKAcceptGame (setup : ℕ → PMF F.Desc) (k₀ : ℕ)
    (P : F.IPAKProver) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← (F.ipaSampleGensWord n d (2 ^ k₀)).eval
  let com ← (P.commit n (d, gw)).eval
  match F.gensOfWord? d (2 ^ k₀) gw, F.carrierOfWord? d com.target with
  | some gens, some target => F.ipaKRunPMF P n d k₀ gens target com.state
  | _, _ => return false

private def combineIPATreeLevels (l0 l1 l2 l3 : List (List IPATreeNodeWord)) :
    List (List IPATreeNodeWord) :=
  (((l0.zip l1).map fun p => p.1 ++ p.2).zip ((l2.zip l3).map fun p => p.1 ++ p.2)).map
    fun p => p.1 ++ p.2

private theorem combineIPATreeLevels_eq_zipWith (l0 l1 l2 l3 : List (List IPATreeNodeWord)) :
    combineIPATreeLevels l0 l1 l2 l3 =
      List.zipWith (· ++ ·) (List.zipWith (· ++ ·) l0 l1) (List.zipWith (· ++ ·) l2 l3) := by
  have hzip : ∀ a b : List (List IPATreeNodeWord),
      ((a.zip b).map fun p => p.1 ++ p.2) = List.zipWith (· ++ ·) a b := fun a b => by
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih => cases b with | nil => rfl | cons y ys =>
      simp [List.zip_cons_cons, List.zipWith_cons_cons, ih ys]
  simp only [combineIPATreeLevels, hzip]

/-- Combine a round message, four challenges mod `q`, and child trees into one `IPATreeWord`. -/
private def mkIPAForkNode (q : ℕ) (rw : IPARoundWord) (xs : List ℕ)
    (t0 t1 t2 t3 : IPATreeWord) : IPATreeWord :=
  { levels := [{ round := rw, challenges := xs.map (· % q) }] ::
      combineIPATreeLevels t0.levels t1.levels t2.levels t3.levels
    leaves := t0.leaves ++ t1.leaves ++ (t2.leaves ++ t3.leaves) }

private theorem computableInPolyTime_mkIPAForkNode :
    ComputableInPolyTime (fun p : ℕ × IPARoundWord × List ℕ ×
        IPATreeWord × IPATreeWord × IPATreeWord × IPATreeWord =>
      mkIPAForkNode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encProd encNat (encProd encIPARoundWord (encProd (encList encNat)
        (encProd encIPATreeWord (encProd encIPATreeWord (encProd encIPATreeWord encIPATreeWord))))))
      encIPATreeWord := by
  realize_ppt [mkIPAForkNode, combineIPATreeLevels]

/-- Recursive `4 ^ r`-branching tree-forking subtree extractor for a fixed constant depth `r`. -/
noncomputable def ipaKForkSubtree (P : F.IPAKProver) (n : ℕ) (d : F.Desc) :
    ℕ → List Bool → ProbComp (Option IPATreeWord)
  | 0, st => do
    let w ← P.finish n (d, st)
    return some { levels := [], leaves := [w] }
  | r + 1, st => do
    let q := F.order d
    let msg ← P.roundMsg n (d, st)
    let xs ← OracleComp.replicate 4 (F.sampleNonzeroExp n d)
    if allFourSquaresDistinct q xs then
      let sub0 ← P.nextState n (d, msg.state, xs.getD 0 0 % q) >>= ipaKForkSubtree P n d r
      let sub1 ← P.nextState n (d, msg.state, xs.getD 1 0 % q) >>= ipaKForkSubtree P n d r
      let sub2 ← P.nextState n (d, msg.state, xs.getD 2 0 % q) >>= ipaKForkSubtree P n d r
      let sub3 ← P.nextState n (d, msg.state, xs.getD 3 0 % q) >>= ipaKForkSubtree P n d r
      return sub0.elim none fun t0 => sub1.elim none fun t1 =>
        sub2.elim none fun t2 => sub3.elim none fun t3 =>
          some (mkIPAForkNode q msg.round xs t0 t1 t2 t3)
    else return none

/-- Multi-round `IPATreeAdversary` obtained by running `P.commit` and `ipaKForkSubtree P k₀`. -/
@[expose] noncomputable def ipaKProverToTreeAdversary (k₀ : ℕ) (P : F.IPAKProver)
    (n : ℕ) (input : F.Desc × IPAGensWord) : ProbComp IPATreeTranscriptWord := do
  let com ← P.commit n input
  let treeOpt ← F.ipaKForkSubtree P n input.1 k₀ com.state
  return ⟨com.target, treeOpt.getD ⟨[], []⟩⟩

/-- Constant-depth `4 ^ k₀` recursive tree-forking witness extractor for an `IPAKProver`. -/
@[expose] noncomputable def ipaKTreeExtract (P : F.IPAKProver) (k₀ : ℕ)
    (n : ℕ) (input : F.Desc × IPAGensWord) : ProbComp (Option IPAKExtractOutputWord) := do
  let com ← P.commit n input
  let treeOpt ← F.ipaKForkSubtree P n input.1 k₀ com.state
  return treeOpt.elim none fun tree =>
    (F.ipaExtractTreeWord input.1 tree).witness?.map fun wWord => ⟨com.target, wWord⟩

/-- Witness-extraction success game for `ipaKTreeExtract P k₀` on `2 ^ k₀` sampled generators. -/
noncomputable def ipaKExtractSuccGame (setup : ℕ → PMF F.Desc) (k₀ : ℕ)
    (P : F.IPAKProver) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← (F.ipaSampleGensWord n d (2 ^ k₀)).eval
  let res ← (F.ipaKTreeExtract P k₀ n (d, gw)).eval
  return open Classical in decide (∃ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k₀))
      (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) (2 ^ k₀)),
    gens.toWord F d = gw ∧ res = some ⟨F.encode d target, w.toWord⟩ ∧ ipaCommit gens w = target)

/-- Soundness-failure game for `ipaKTreeExtract`: the depth-`k₀` forked subtree accepts `P`
against `gw`, yet `ipaExtractTreeWord` extracts a nontrivial `DLRelation`. -/
noncomputable def ipaKExtractFailGame (setup : ℕ → PMF F.Desc) (k₀ : ℕ) (P : F.IPAKProver)
    (n : ℕ) : Game :=
  F.ipaTreeSoundGame setup (fun _ => k₀) (F.ipaKProverToTreeAdversary k₀ P) n

private theorem isPPTOn_ipaKForkSubtree {P : F.IPAKProver} (hP : P.IsPPT) :
    ∀ r : ℕ, IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (Turing.MultiTapeTM.encOption encIPATreeWord) fun p => F.ipaKForkSubtree P p.1 p.2.1 r p.2.2
  | 0 => by
    have _ := hP.2.2.2
    realize_ppt [ipaKForkSubtree]
  | r + 1 => by
    have _ := hP.2.1
    have _ := hP.2.2.1
    have _ := isPPTOn_ipaKForkSubtree hP r
    have _ := computableInPolyTime_mkIPAForkNode
    realize_ppt [ipaKForkSubtree, allFourSquaresDistinct]

/-- For every fixed constant `k₀ : ℕ`, `ipaKProverToTreeAdversary k₀ P` is uniform strict PPT
whenever `P` is uniform strict PPT. -/
theorem isPPT_ipaKProverToTreeAdversary (k₀ : ℕ) {P : F.IPAKProver} (hP : P.IsPPT) :
    IPATreeAdversary.IsPPT (F := F) (F.ipaKProverToTreeAdversary k₀ P) := by
  dsimp only [IPATreeAdversary.IsPPT]
  have _ := hP.1
  have _ := isPPTOn_ipaKForkSubtree (F := F) hP k₀
  realize_ppt [ipaKProverToTreeAdversary]

/-- For every fixed constant `k₀ : ℕ`, `ipaKTreeExtract P k₀` is uniform strict PPT whenever `P`
is uniform strict PPT. -/
theorem isPPTOn_ipaKTreeExtract {P : F.IPAKProver} (hP : P.IsPPT) (k₀ : ℕ) :
    IsPPTOn F.encIPATreeChallengeInput (encSilentOption encIPAKExtractOutputWord)
      fun input => F.ipaKTreeExtract P k₀ input.1 input.2 := by
  have _ := hP.1
  have _ := isPPTOn_ipaKForkSubtree (F := F) hP k₀
  have _ : ComputableInPolyTime (fun p : (ℕ × F.Desc × IPAGensWord) × IPATreeWord =>
      F.ipaExtractTreeWord p.1.2.1 p.2)
      (encProd F.encIPATreeChallengeInput encIPATreeWord) encIPAExtractResultWord :=
    F.computableInPolyTime_ipaExtractTreeWord (by realize_ppt) (by realize_ppt)
  realize_ppt [ipaKTreeExtract]

/-- **Negligible relation failure under `DiscreteLog`**: for fixed `k₀ : ℕ`, any PPT `IPAKProver`
produces a forked tree yielding a nontrivial `DLRelation` only with negligible probability. -/
theorem DiscreteLog.negligible_ipaKExtractFailGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) (k₀ : ℕ)
    {P : F.IPAKProver} (hP : P.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaKExtractFailGame setup k₀ P n) :=
  DiscreteLog.negligible_ipaTreeSoundGame hDL (ComputableInPolyTime.const _)
    (F.isPPT_ipaKProverToTreeAdversary k₀ hP)

/-- Geometric `4`-ary tree-branching accumulator: `geomFour r = (4 ^ r - 1) / 3`. -/
@[expose] def geomFour : ℕ → ℕ
  | 0 => 0
  | r + 1 => 4 * geomFour r + 1

private def ipaKForkTreeAccepts (d : F.Desc) {r : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r)) (target : F.Carrier d)
    (treeOpt : Option IPATreeWord) : Prop :=
  ∃ (tree : IPATreeWord) (t : IPATree (ZMod (F.order d)) (F.Carrier d) r),
    treeOpt = some tree ∧ t.toWord F d = tree ∧ t.Accepts gens target

private theorem ipaKForkTreeAccepts_zero (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ 0))
    (target : F.Carrier d) (wWord : IPAWitnessWord)
    (hw : ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ 0),
      w.toWord = wWord ∧ ipaCommit gens w = target) :
    F.ipaKForkTreeAccepts d gens target (some { levels := [], leaves := [wWord] }) := by
  rcases hw with ⟨w, rfl, rfl⟩
  refine ⟨_, IPATree.leaf (w.a 0) (w.b 0), rfl,
    by simp [IPATree.toWord, IPAWitness.toWord, List.ofFn_succ], ?_⟩
  have hwEq : ({ a := fun _ => w.a 0, b := fun _ => w.b 0 } :
      IPAWitness (ZMod (F.order d)) (2 ^ 0)) = w := by
    cases w; congr 1 <;> funext i <;> rw [Fin.eq_zero i]
  simp only [IPATree.Accepts, hwEq]

open Classical in
private noncomputable def forkKernelPMF (P : F.IPAKProver) (n : ℕ) (d : F.Desc) (r : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (r + 1))) (target : F.Carrier d)
    (round : IPARound (F.Carrier d)) (stMsg : List Bool)
    (y : Fin 4 → ZMod (F.order d)) : PMF Bool :=
  if hy : Pairwise (fun i j : Fin 4 => y i ^ 2 ≠ y j ^ 2) ∧ ∀ i : Fin 4, y i ≠ 0 then
    let x : Fin 4 → (ZMod (F.order d))ˣ := fun i => Units.mk0 (y i) (hy.2 i)
    let br (i : Fin 4) : PMF Bool :=
      (P.nextState n (d, stMsg, (y i).val)).eval.bind fun st =>
        (F.ipaKForkSubtree P n d r st).eval.bind fun sub => PMF.pure (open Classical in
          decide (F.ipaKForkTreeAccepts d (ipaFoldGenerators gens (x i))
            (ipaFoldTarget target round (x i)) sub))
    br 0 |>.bind fun b0 => br 1 |>.bind fun b1 =>
      br 2 |>.bind fun b2 => br 3 |>.bind fun b3 => PMF.pure (b0 && b1 && b2 && b3)
  else PMF.pure false

private theorem forkKernelPMF_le_subtree (P : F.IPAKProver) (n : ℕ) (d : F.Desc) (r : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (r + 1))) (target : F.Carrier d)
    (round : IPARound (F.Carrier d)) (stMsg : List Bool) :
    ((PMF.iid (PMF.map Nat.cast (F.sampleNonzeroExp n d).eval) 4).bind
      (F.forkKernelPMF P n d r gens target round stMsg)) true ≤
      ((ProbComp.eval (OracleComp.replicate 4 (F.sampleNonzeroExp n d))).bind fun xs =>
        (if allFourSquaresDistinct (F.order d) xs then
          (P.nextState n (d, stMsg, xs.getD 0 0 % F.order d)).eval.bind fun st0 =>
          (F.ipaKForkSubtree P n d r st0).eval.bind fun s0 =>
          (P.nextState n (d, stMsg, xs.getD 1 0 % F.order d)).eval.bind fun st1 =>
          (F.ipaKForkSubtree P n d r st1).eval.bind fun s1 =>
          (P.nextState n (d, stMsg, xs.getD 2 0 % F.order d)).eval.bind fun st2 =>
          (F.ipaKForkSubtree P n d r st2).eval.bind fun s2 =>
          (P.nextState n (d, stMsg, xs.getD 3 0 % F.order d)).eval.bind fun st3 =>
          (F.ipaKForkSubtree P n d r st3).eval.bind fun s3 =>
          PMF.pure (s0.elim none fun t0 => s1.elim none fun t1 =>
            s2.elim none fun t2 => s3.elim none fun t3 =>
              some (mkIPAForkNode (F.order d) (round.toWord F d) xs t0 t1 t2 t3))
        else PMF.pure none).bind fun opt =>
          PMF.pure (open Classical in decide (F.ipaKForkTreeAccepts d gens target opt))) true := by
  classical
  rw [PMF.iid_map, PMF.bind_map, ProbComp.eval_replicate_iid, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun f _ => ?_
  dsimp only [Function.comp_apply, forkKernelPMF]
  by_cases hy : Pairwise (fun i j : Fin 4 => (f i : ZMod (F.order d)) ^ 2 ≠
      (f j : ZMod (F.order d)) ^ 2) ∧ ∀ i : Fin 4, (f i : ZMod (F.order d)) ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hy)]
    have hget (j : Fin 4) : (List.ofFn f).getD j.val 0 = f j := by fin_cases j <;> rfl
    have hsq := allFourSquaresDistinct_of_units (fun i => Units.mk0 _ (hy.2 i)) hy.1
      (xs := List.ofFn f) (by simp) fun j => by rw [hget j, Units.val_mk0]
    simp only [hsq, ↓reduceIte, ZMod.val_natCast, PMF.bind_bind, PMF.pure_bind]
    have mono2 {α β : Type} {μ : PMF α} {K : α → PMF β} {f g : α → β → PMF Bool}
        (h : ∀ a b, (f a b) true ≤ (g a b) true) :
        (μ.bind fun a => (K a).bind (f a)) true ≤ (μ.bind fun a => (K a).bind (g a)) true :=
      Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun b _ => h a b
    refine mono2 fun _ s0 => mono2 fun _ s1 => mono2 fun _ s2 => mono2 fun _ s3 => ?_
    simp only [PMF.pure_apply, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hA hB
    all_goals first | exact le_rfl | exact zero_le | (
      rcases hA with ⟨⟨⟨⟨_, t0, h0, ht0, ha0⟩, ⟨_, t1, h1, ht1, ha1⟩⟩,
        ⟨_, t2, h2, ht2, ha2⟩⟩, ⟨_, t3, h3, ht3, ha3⟩⟩
      subst h0 h1 h2 h3
      exact absurd ⟨_, IPATree.node round (fun i => Units.mk0 _ (hy.2 i)) hy.1 ![t0, t1, t2, t3],
        rfl, by simp [mkIPAForkNode, IPATree.toWord, combineIPATreeLevels_eq_zipWith, ht0, ht1,
          ht2, ht3, ZMod.val_natCast, List.ofFn_succ],
        fun i => by fin_cases i <;> assumption⟩ hB)
  · simp only [dite_eq_right_of_eq_false (eq_false hy), PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]

private theorem pow_ipaKForkSubtree_le_succ (P : F.IPAKProver) (n : ℕ) (d : F.Desc) (r : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (r + 1))) (target : F.Carrier d)
    (st : List Bool) (ih : ∀ (gens' : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r))
        (target' : F.Carrier d) (st' : List Bool),
      ((F.ipaKRunPMF P n d r gens' target' st') true).toReal ^ (4 ^ r) ≤
        (((F.ipaKForkSubtree P n d r st').eval.bind fun opt =>
          PMF.pure (open Classical in decide (F.ipaKForkTreeAccepts d gens' target' opt)))
            true).toReal + (geomFour r : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n)) :
    ((F.ipaKRunPMF P n d (r + 1) gens target st) true).toReal ^ (4 ^ (r + 1)) ≤
      (((F.ipaKForkSubtree P n d (r + 1) st).eval.bind fun opt =>
        PMF.pure (open Classical in decide (F.ipaKForkTreeAccepts d gens target opt)))
          true).toReal +
        (geomFour (r + 1) : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n) := by
  classical
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hq1 : 0 < (F.order d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (F.prime_order d).one_lt)
  rw [ipaKRunPMF, ipaKForkSubtree]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, apply_ite ProbComp.eval,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
  refine Probability.PMF.pow_four_pow_bind_bool_le _ (r + 1) _ _ fun msg _ => ?_
  cases hro : F.roundOfWord? d msg.round with
  | none =>
    simp only [PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, zero_pow (pow_ne_zero (r + 1) (by decide : 4 ≠ 0))]
    positivity
  | some round =>
    rw [Probability.PMF.bind_apply_toReal_tsum, tsum_fintype]
    let brTree (x : (ZMod (F.order d))ˣ) : PMF Bool :=
      (P.nextState n (d, msg.state, (x : ZMod (F.order d)).val)).eval.bind fun stN =>
        (F.ipaKForkSubtree P n d r stN).eval.bind fun opt => PMF.pure (decide
          (F.ipaKForkTreeAccepts d (ipaFoldGenerators gens x) (ipaFoldTarget target round x) opt))
    have h1 := Probability.PMF.sum_pow_four_pow_succ_le_iid_bool
      (Probability.PMF.uniformOfFintype _) r (by positivity) _ brTree fun x =>
        Probability.PMF.pow_four_pow_bind_bool_le _ r _ _ fun _ _ => ih _ _ _
    have h2 := sum_uniformUnits_four_prod_le (F.order d) brTree
      (F.forkKernelPMF P n d r gens target round msg.state) fun f hsq => by
        dsimp only [forkKernelPMF, brTree]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hsq, fun i => (f i).ne_zero⟩)]
        simp only [show ∀ i : Fin 4, Units.mk0 (f i : ZMod (F.order d)) (f i).ne_zero = f i from
          fun _ => Units.ext rfl, Probability.PMF.toReal_bind_and4, Fin.prod_univ_four]
        exact le_rfl
    rw [← PMF.iid_uniformOfFintype, ← PMF.iid_map] at h2
    have hhop := (Game.apply_true_le_of_advantage_le (Game.advantage_bind_le_of_closeTo
      (Probability.CloseTo.iid (F.closeTo_sampleNonzeroExp_units n d) 4).symm
      (F.forkKernelPMF P n d r gens target round msg.state))).1
    ennreal_to_real at hhop; push_cast at hhop; rw [mul_one_div] at hhop
    rw [show (geomFour (r + 1) : ℝ) = 4 * geomFour r + 1 by simp only [geomFour]; push_cast; ring]
    have hfk := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (F.forkKernelPMF_le_subtree P n d r gens target round msg.state)
    rw [(F.roundOfWord?_eq_some_iff d _ _).mp hro] at hfk
    linarith [h1, h2, hhop, hfk]

private theorem pow_ipaKForkSubtree_le (P : F.IPAKProver) (n : ℕ) (d : F.Desc) :
    ∀ (r : ℕ) (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r))
      (target : F.Carrier d) (st : List Bool),
      ((F.ipaKRunPMF P n d r gens target st) true).toReal ^ (4 ^ r) ≤
        (((F.ipaKForkSubtree P n d r st).eval.bind fun opt =>
          PMF.pure (open Classical in decide (F.ipaKForkTreeAccepts d gens target opt)))
            true).toReal + (geomFour r : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n)
  | 0, gens, target, st => by
    classical
    simp only [pow_zero, pow_one, geomFour, Nat.cast_zero, zero_mul, add_zero, ipaKRunPMF,
      ipaKForkSubtree, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun wWord _ => ?_)
    simp only [PMF.monad_pure_eq_pure, PMF.pure_apply, true_eq_decide_iff]
    by_cases hw : ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ 0),
        w.toWord = wWord ∧ ipaCommit gens w = target
    · simp only [hw, F.ipaKForkTreeAccepts_zero d gens target wWord hw, ↓reduceIte, le_rfl]
    · simp only [hw, ↓reduceIte, zero_le]
  | r + 1, gens, target, st =>
    F.pow_ipaKForkSubtree_le_succ P n d r gens target st (pow_ipaKForkSubtree_le P n d r)

private theorem ipaKAccept_tree_le_succ_add_fail (setup : ℕ → PMF F.Desc) (k₀ : ℕ)
    (P : F.IPAKProver) (n : ℕ) : ((setup n).bind fun d =>
      (F.ipaSampleGensWord n d (2 ^ k₀)).eval.bind fun gw =>
      (P.commit n (d, gw)).eval.bind fun com =>
      match F.gensOfWord? d (2 ^ k₀) gw, F.carrierOfWord? d com.target with
      | some gens, some target =>
        (F.ipaKForkSubtree P n d k₀ com.state).eval.bind fun opt =>
          PMF.pure (open Classical in decide (F.ipaKForkTreeAccepts d gens target opt))
      | _, _ => PMF.pure false) true ≤
      (Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n) : ℝ≥0∞) +
        (Game.succProbability (F.ipaKExtractFailGame setup k₀ P n) : ℝ≥0∞) := by
  classical
  rw [Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  simp only [ipaKExtractSuccGame, ipaKExtractFailGame, ipaTreeSoundGame,
    ipaKProverToTreeAdversary, ipaKTreeExtract, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun d _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun gw _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun com _ => ?_
  cases hgw : F.gensOfWord? d (2 ^ k₀) gw <;> [simp [PMF.pure_apply]; skip]
  case some gens =>
  cases htar : F.carrierOfWord? d com.target <;> [simp [PMF.pure_apply]; skip]
  case some target =>
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun opt _ => ?_
  simp only [PMF.pure_bind, PMF.pure_apply, true_eq_decide_iff]
  by_cases hacc : F.ipaKForkTreeAccepts d gens target opt
  · obtain ⟨tree, t, rfl, ht, hta⟩ := hacc
    simp only [show F.ipaKForkTreeAccepts d gens target (some tree) from ⟨tree, t, rfl, ht, hta⟩,
      ↓reduceIte]
    cases hext : F.ipaExtractTreeWord d tree with
    | witness wWord =>
      obtain ⟨w, hwWord, hwCom⟩ :=
        F.ipaExtractTreeWord_witness_spec d t gens target hta (ht.symm ▸ hext)
      refine le_trans ?_ le_self_add
      split_ifs with hS
      · exact le_rfl
      · exact absurd ⟨gens, target, w, (F.gensOfWord?_eq_some_iff _ _ _ _).mp hgw,
          by simp [hext, IPAExtractResultWord.witness?, hwWord,
            (F.carrierOfWord?_eq_some_iff _ _ _).mp htar], hwCom⟩ hS
    | relation relWord =>
      simp only [Option.getD_some]
      refine le_add_of_nonneg_of_le zero_le ?_
      split_ifs with hF
      · exact le_rfl
      · exact absurd ⟨⟨gens, target, t, (F.gensOfWord?_eq_some_iff _ _ _ _).mp hgw,
          (F.carrierOfWord?_eq_some_iff _ _ _).mp htar, ht, hta⟩, relWord, hext⟩ hF
  · simp [hacc]

private theorem pow_ipaKAcceptGame_le_err (setup : ℕ → PMF F.Desc) (k₀ : ℕ)
    (P : F.IPAKProver) (n : ℕ) {err : F.Desc → ℝ} {B : ℝ}
    (herr0 : ∀ d ∈ (setup n).support, 0 ≤ err d) (herr1 : ∀ d ∈ (setup n).support, err d ≤ 1)
    (herrB : ∀ d ∈ (setup n).support,
      min 1 ((geomFour k₀ : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n)) ≤ err d)
    (hE : ∑' d, ((setup n) d).toReal * err d ≤ B) :
    (Game.succProbability (F.ipaKAcceptGame setup k₀ P n) : ℝ) ^ (4 ^ k₀) ≤
      (Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n) : ℝ) +
        (Game.succProbability (F.ipaKExtractFailGame setup k₀ P n) : ℝ) + B := by
  classical
  let wrap (M : ∀ d, IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k₀) →
      F.Carrier d → IPAKCommitWord → PMF Bool) (d : F.Desc) : PMF Bool :=
    (F.ipaSampleGensWord n d (2 ^ k₀)).eval.bind fun gw =>
      (P.commit n (d, gw)).eval.bind fun com =>
      match F.gensOfWord? d (2 ^ k₀) gw, F.carrierOfWord? d com.target with
      | some gens, some target => M d gens target com
      | _, _ => PMF.pure false
  have hpow := Probability.PMF.pow_four_pow_bind_bool_le_expect (setup n) k₀
    (wrap fun d gens target com => F.ipaKRunPMF P n d k₀ gens target com.state)
    (wrap fun d gens target com => (F.ipaKForkSubtree P n d k₀ com.state).eval.bind fun opt =>
      PMF.pure (decide (F.ipaKForkTreeAccepts d gens target opt))) herr0 herr1 fun d hd => by
    have hnonneg : (0 : ℝ) ≤ (geomFour k₀ : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (by norm_num)
        (sub_nonneg.mpr (by exact_mod_cast (F.prime_order d).one_lt.le))) (by positivity))
    refine Probability.PMF.pow_four_pow_bind_bool_min_le _ k₀ _ _ (herrB d hd) fun gw _ =>
      Probability.PMF.pow_four_pow_bind_bool_le _ k₀ _ _ fun com _ => ?_
    cases F.gensOfWord? d (2 ^ k₀) gw <;> cases F.carrierOfWord? d com.target <;> dsimp only
    all_goals first
      | simpa only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
          zero_pow (pow_ne_zero k₀ (by decide : 4 ≠ 0)), zero_add] using hnonneg
      | exact F.pow_ipaKForkSubtree_le P n d k₀ _ _ com.state
  have hbound := F.ipaKAccept_tree_le_succ_add_fail setup k₀ P n
  ennreal_to_real at hbound
  rw [Game.coe_succProbability]
  simp only [ipaKAcceptGame, wrap, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hpow ⊢
  linarith [hpow, hbound, hE]

/-- **Concrete constant-round `4 ^ k₀` extraction bound**: across any setup producing groups of
order at least `m ≥ 2`, `(accProb) ^ (4 ^ k₀)` is bounded by extracted witness probability plus
extracted relation-break failure plus `geomFour k₀ * (12 / (m - 1) + 4 / 2 ^ n)`. -/
theorem pow_succProbability_ipaKAcceptGame_le (setup : ℕ → PMF F.Desc) (k₀ : ℕ)
    (P : F.IPAKProver) {n m : ℕ} (hm2 : 2 ≤ m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaKAcceptGame setup k₀ P n) : ℝ) ^ (4 ^ k₀) ≤
      (Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n) : ℝ) +
        (Game.succProbability (F.ipaKExtractFailGame setup k₀ P n) : ℝ) +
        (geomFour k₀ : ℝ) * (12 / ((m : ℝ) - 1) + 4 / (2 : ℝ) ^ n) := by
  let B : ℝ := (geomFour k₀ : ℝ) * (12 / ((m : ℝ) - 1) + 4 / (2 : ℝ) ^ n)
  have hmpos : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  by_cases hB1 : 1 ≤ B
  · have h1 : (Game.succProbability (F.ipaKAcceptGame setup k₀ P n) : ℝ) ^ (4 ^ k₀) ≤ 1 :=
      pow_le_one₀ (NNReal.coe_nonneg _) (by exact_mod_cast Game.succProbability_le_one _)
    linarith [NNReal.coe_nonneg (Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n)),
      NNReal.coe_nonneg (Game.succProbability (F.ipaKExtractFailGame setup k₀ P n))]
  · refine F.pow_ipaKAcceptGame_le_err setup k₀ P n (err := fun _ => B) (B := B)
      (fun _ _ => by positivity) (fun _ _ => le_of_not_ge hB1) (fun d hd => ?_)
      (by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul])
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_left (by norm_num) hmpos
        (sub_le_sub_right (by exact_mod_cast hm d hd) 1)) le_rfl) (Nat.cast_nonneg _))

private theorem sum_setup_err_le_zeroGuesser (setup : ℕ → PMF F.Desc) (k₀ n : ℕ) :
    ∑' d, ((setup n) d).toReal *
        min 1 ((geomFour k₀ : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n)) ≤
      24 * (geomFour k₀ : ℝ) *
        (Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) : ℝ) +
        4 * (geomFour k₀ : ℝ) / (2 : ℝ) ^ n := by
  have hzd : (Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) : ℝ) =
      ∑' d, ((setup n) d).toReal * (F.order d : ℝ)⁻¹ := by
    rw [Game.coe_succProbability, F.discreteLogGame_dlogZeroGuesser_eq setup n,
      ENNReal.tsum_toReal_eq fun d => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (F.prime_order d).ne_zero))]
    exact tsum_congr fun d => by ennreal_to_real
  have hq2 : ∀ d, (2 : ℝ) ≤ (F.order d : ℝ) := fun d => by exact_mod_cast (F.prime_order d).two_le
  have hf := Probability.PMF.summable_toReal_mul_unit (setup n)
    (f := fun d => min 1 ((geomFour k₀ : ℝ) * (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n)))
    (fun d _ => le_min zero_le_one (by
      have : 0 < (F.order d : ℝ) - 1 := by linarith [hq2 d]
      positivity)) fun _ _ => min_le_left _ _
  have hg := Probability.PMF.summable_toReal_mul_unit (setup n) (f := fun d => (F.order d : ℝ)⁻¹)
    (fun _ _ => by positivity) fun d _ => inv_le_one_of_one_le₀ (by linarith [hq2 d])
  have haff := Probability.PMF.tsum_toReal_mul_le_affine_of_support (setup n) hf hg
      (a := 4 * (geomFour k₀ : ℝ) / (2 : ℝ) ^ n) (b := 24 * (geomFour k₀ : ℝ)) fun d _ => by
    have hinv : 12 / ((F.order d : ℝ) - 1) ≤ 24 * (F.order d : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by linarith [hq2 d]), mul_assoc, ← div_eq_inv_mul, mul_div_assoc',
        le_div_iff₀ (by linarith [hq2 d])]
      linarith [hq2 d]
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add hinv le_rfl)
      (Nat.cast_nonneg _)).trans_eq (by ring))
  rw [hzd]
  exact haff.trans_eq (by ring)

/-- **Asymptotic constant-round extraction under `DiscreteLog`**: for fixed `k₀ : ℕ` and any
PPT `P`, `(accProb) ^ (4 ^ k₀) ≤ extractSucc + ν n` for negligible `ν` (no min-order assumption). -/
theorem DiscreteLog.succProbability_ipaKAcceptGame_pow_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) (k₀ : ℕ)
    {P : F.IPAKProver} (hP : P.IsPPT) : ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaKAcceptGame setup k₀ P n) : ℝ) ^ (4 ^ k₀) ≤
        (Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n) : ℝ) + (ν n : ℝ) := by
  let ν : ℕ → ℝ≥0 := fun n => Game.succProbability (F.ipaKExtractFailGame setup k₀ P n) +
      24 * (geomFour k₀ : ℝ≥0) *
        Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) +
      ((4 * geomFour k₀ : ℕ) : ℝ≥0) / 2 ^ n
  have _ := DiscreteLog.negligible_ipaKExtractFailGame hDL k₀ hP
  have _ := hDL _ F.isPPTOn_dlogZeroGuesser
  refine ⟨ν, by negligible [ν], fun n => ?_⟩
  have h2 := F.pow_ipaKAcceptGame_le_err setup k₀ P n
    (fun d _ => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg
      (by norm_num) (sub_nonneg.mpr (by exact_mod_cast (F.prime_order d).one_lt.le)))
      (by positivity))))
    (fun _ _ => min_le_left _ _) (fun _ _ => le_rfl) (F.sum_setup_err_le_zeroGuesser setup k₀ n)
  simpa [ν, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow,
    NNReal.coe_natCast, add_assoc] using h2

/-! ### Honest constant-round prover, completeness, and `q ≤ 7` sharpness -/

private structure IPAKHonestState where
  g : List (List Bool)
  h : List (List Bool)
  u : List Bool
  a : List ℕ
  b : List ℕ
  deriving DecidableEq

private dec_structure encIPAKHonestState decIPAKHonestState : IPAKHonestState where
  g : (Decoder.list Decoder.bits), h : (Decoder.list Decoder.bits), u : Decoder.bits,
  a : (Decoder.list Decoder.nat), b : (Decoder.list Decoder.nat)

private noncomputable def IPAKHonestState.ofTyped (d : F.Desc) (r : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ r)) : IPAKHonestState :=
  ⟨(gens.toWord F d).g, (gens.toWord F d).h, (gens.toWord F d).u, w.toWord.a, w.toWord.b⟩

private def honestCommitAux (d : F.Desc) (m : ℕ) (gw : IPAGensWord) (a b : List ℕ) : List Bool :=
  F.add (d, F.add (d, F.addScaledList d m (F.encode d 0) a gw.g,
    F.addScaledList d m (F.encode d 0) b gw.h), F.smul (d, dotProductNat (F.order d) a b, gw.u))

private theorem honestCommitAux_toWord (d : F.Desc) {m : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) m) (w : IPAWitness (ZMod (F.order d)) m) :
    F.honestCommitAux d m (gens.toWord F d) w.toWord.a w.toWord.b =
      F.encode d (ipaCommit gens w) := by
  simp only [honestCommitAux, IPAGens.toWord, IPAWitness.toWord, F.addScaledList_ofFn, zero_add,
    dotProductNat_ofFn, F.add_encode, F.smul_encode, ipaCommit]

private def foldHalfAux (d : F.Desc) (c₁ c₂ : ℕ) :
    ℕ → List (List Bool) → List (List Bool) → List (List Bool)
  | 0, _, _ => []
  | m + 1, xs, ys => F.add (d, F.smul (d, c₁, xs.headD []), F.smul (d, c₂, ys.headD [])) ::
      foldHalfAux d c₁ c₂ m xs.tail ys.tail

private theorem computableInPolyTime_foldHalfAux {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {c₁ c₂ : α → ℕ} {xs ys : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hc₂ : ComputableInPolyTime c₂ enc encNat) (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hys : ComputableInPolyTime ys enc (encList encBits)) :
    ∀ m : ℕ, ComputableInPolyTime (fun x => F.foldHalfAux (d x) (c₁ x) (c₂ x) m (xs x) (ys x))
      enc (encList encBits)
  | 0 => by realize_ppt [foldHalfAux]
  | m + 1 => by
    have _ := computableInPolyTime_foldHalfAux hd hc₁ hc₂
      (xs := fun x => (xs x).tail) (ys := fun x => (ys x).tail) (by realize_ppt) (by realize_ppt) m
    unfold foldHalfAux
    realize_ppt

private theorem foldHalfAux_ofFn (d : F.Desc) (c₁ c₂ : ℕ) : ∀ (m : ℕ) (u v : Fin m → F.Carrier d),
      F.foldHalfAux d c₁ c₂ m (List.ofFn fun i => F.encode d (u i))
          (List.ofFn fun i => F.encode d (v i)) = List.ofFn fun i : Fin m =>
          F.encode d ((c₁ : ZMod (F.order d)) • u i + (c₂ : ZMod (F.order d)) • v i)
  | 0, _, _ => rfl
  | m + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, foldHalfAux, List.headD_cons,
      List.headD_cons, List.tail_cons, List.tail_cons, F.smul_encode, F.smul_encode,
      F.add_encode, foldHalfAux_ofFn d c₁ c₂ m]

private def honestCrossTermsAux (d : F.Desc) : ℕ → IPAKHonestState → IPARoundWord
  | 0, _ => ⟨[], []⟩
  | r + 1, s =>
    if s.a.length = 2 ^ (r + 1) then
      let m := 2 ^ r
      ⟨F.add (d, F.add (d, F.addScaledList d m (F.encode d 0) (s.a.take m) (s.g.drop m),
          F.addScaledList d m (F.encode d 0) (s.b.drop m) (s.h.take m)),
          F.smul (d, dotProductNat (F.order d) (s.a.take m) (s.b.drop m), s.u)),
        F.add (d, F.add (d, F.addScaledList d m (F.encode d 0) (s.a.drop m) (s.g.take m),
          F.addScaledList d m (F.encode d 0) (s.b.take m) (s.h.drop m)),
          F.smul (d, dotProductNat (F.order d) (s.a.drop m) (s.b.take m), s.u))⟩
    else honestCrossTermsAux d r s

private theorem computableInPolyTime_honestCrossTermsAux {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {s : α → IPAKHonestState} (hd : ComputableInPolyTime d enc F.encDesc)
    (hs : ComputableInPolyTime s enc encIPAKHonestState) :
    ∀ k₀ : ℕ, ComputableInPolyTime (fun x => F.honestCrossTermsAux (d x) k₀ (s x))
      enc encIPARoundWord
  | 0 => by realize_ppt [honestCrossTermsAux]
  | r + 1 => by
    have _ := computableInPolyTime_honestCrossTermsAux hd hs r
    unfold honestCrossTermsAux
    realize_ppt

private theorem honestCrossTermsAux_ofTyped (d : F.Desc) : ∀ (k₀ r : ℕ), r + 1 ≤ k₀ →
      ∀ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (r + 1)))
        (w : IPAWitness (ZMod (F.order d)) (2 ^ (r + 1))),
        F.honestCrossTermsAux d k₀ (IPAKHonestState.ofTyped F d (r + 1) gens w) =
          (ipaCrossTerms gens w).toWord F d
  | 0, r, hk, _, _ => by omega
  | k + 1, r, _, gens, w => by
    unfold honestCrossTermsAux
    by_cases hrk : r = k
    · subst hrk
      simp only [IPAKHonestState.ofTyped, IPAWitness.toWord, IPAGens.toWord, List.length_ofFn,
        ↓reduceIte, PrimeOrderGroupFamily.take_ofFn_leftIdx,
        PrimeOrderGroupFamily.drop_ofFn_rightIdx, F.addScaledList_ofFn, zero_add,
        dotProductNat_ofFn, F.add_encode, F.smul_encode, IPARound.toWord, ipaCrossTerms]
      rfl
    · have hlt : 2 ^ (r + 1) ≠ 2 ^ (k + 1) := (Nat.pow_lt_pow_right (by omega) (by omega)).ne
      simp only [IPAKHonestState.ofTyped, IPAWitness.toWord, List.length_ofFn, hlt, ↓reduceIte]
      exact honestCrossTermsAux_ofTyped d k r (by omega) gens w

private def honestNextState (d : F.Desc) : ℕ → IPAKHonestState → ℕ → List Bool
  | 0, s, _ => encIPAKHonestState s
  | r + 1, s, x =>
    if s.a.length = 2 ^ (r + 1) then
      let m := 2 ^ r
      let q := F.order d
      let w' := ipaFoldWitnessWord q ⟨s.a, s.b⟩ x
      encIPAKHonestState ⟨F.foldHalfAux d (invModNat q x) (x % q) m (s.g.take m) (s.g.drop m),
          F.foldHalfAux d (x % q) (invModNat q x) m (s.h.take m) (s.h.drop m), s.u, w'.a, w'.b⟩
    else honestNextState d r s x

private theorem computableInPolyTime_honestNextState {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {s : α → IPAKHonestState} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hs : ComputableInPolyTime s enc encIPAKHonestState)
    (hx : ComputableInPolyTime x enc encNat) :
    ∀ k₀ : ℕ, ComputableInPolyTime (fun p => F.honestNextState (d p) k₀ (s p) (x p)) enc encBits
  | 0 => by realize_ppt [honestNextState]
  | r + 1 => by
    have _ := computableInPolyTime_honestNextState hd hs hx r
    have _ := F.computableInPolyTime_foldHalfAux hd (c₁ := fun p => invModNat (F.order (d p)) (x p))
      (c₂ := fun p => x p % F.order (d p)) (xs := fun p => (s p).g.take (2 ^ r))
      (ys := fun p => (s p).g.drop (2 ^ r)) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (2 ^ r)
    have _ := F.computableInPolyTime_foldHalfAux hd (c₁ := fun p => x p % F.order (d p))
      (c₂ := fun p => invModNat (F.order (d p)) (x p)) (xs := fun p => (s p).h.take (2 ^ r))
      (ys := fun p => (s p).h.drop (2 ^ r)) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (2 ^ r)
    unfold honestNextState
    realize_ppt

private theorem honestNextState_ofTyped (d : F.Desc) : ∀ (k₀ r : ℕ), r + 1 ≤ k₀ →
      ∀ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (r + 1)))
        (w : IPAWitness (ZMod (F.order d)) (2 ^ (r + 1))) (x : (ZMod (F.order d))ˣ),
        F.honestNextState d k₀ (IPAKHonestState.ofTyped F d (r + 1) gens w)
            (x : ZMod (F.order d)).val =
          encIPAKHonestState (IPAKHonestState.ofTyped F d r (ipaFoldGenerators gens x)
            (ipaFoldWitness w x))
  | 0, r, hk, _, _, _ => by omega
  | k + 1, r, _, gens, w, x => by
    unfold honestNextState
    by_cases hrk : r = k
    · subst hrk
      have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
      have hx0 : ((x : ZMod (F.order d)).val : ZMod (F.order d)) = x := ZMod.natCast_zmod_val _
      have hw' : ipaFoldWitnessWord (F.order d)
            { a := List.ofFn fun i => (w.a i).val, b := List.ofFn fun i => (w.b i).val }
            (x : ZMod (F.order d)).val = (ipaFoldWitness w x).toWord :=
        ipaFoldWitnessWord_toWord w x
      simp only [IPAKHonestState.ofTyped, IPAWitness.toWord, IPAGens.toWord, List.length_ofFn,
        ↓reduceIte, PrimeOrderGroupFamily.take_ofFn_leftIdx,
        PrimeOrderGroupFamily.drop_ofFn_rightIdx, foldHalfAux_ofFn,
        show (((x : ZMod (F.order d)).val % F.order d : ℕ) : ZMod (F.order d)) = x by
          rw [ZMod.natCast_mod, hx0],
        show (invModNat (F.order d) (x : ZMod (F.order d)).val : ZMod (F.order d)) =
          (x⁻¹ : (ZMod (F.order d))ˣ).val by
          rw [invModNat_cast (hx0.symm ▸ x.ne_zero), hx0, Units.val_inv_eq_inv_val], hw']
      rfl
    · have hlt : 2 ^ (r + 1) ≠ 2 ^ (k + 1) := (Nat.pow_lt_pow_right (by omega) (by omega)).ne
      simp only [IPAKHonestState.ofTyped, IPAWitness.toWord, List.length_ofFn, hlt, ↓reduceIte]
      exact honestNextState_ofTyped d k r (by omega) gens w x

/-- Honest `k₀`-round interactive prover committing to the all-ones depth-`k₀` witness `w₀`
and halving generators and witness coordinates according to `ipaCrossTerms` and `ipaFold*`. -/
def honestIPAKProver (k₀ : ℕ) : F.IPAKProver where
  commit _ p :=
    let ones := List.replicate (2 ^ k₀) 1
    return ⟨F.honestCommitAux p.1 (2 ^ k₀) p.2 ones ones,
      encIPAKHonestState ⟨p.2.g, p.2.h, p.2.u, ones, ones⟩⟩
  roundMsg _ p := return ⟨F.honestCrossTermsAux p.1 k₀ (decIPAKHonestState.decode p.2), p.2⟩
  nextState _ p := match p with
    | (d, st, x) => return F.honestNextState d k₀ (decIPAKHonestState.decode st) x
  finish _ p :=
    let s := decIPAKHonestState.decode p.2
    return ⟨s.a, s.b⟩

/-- For every fixed constant `k₀ : ℕ`, `honestIPAKProver k₀` is uniform strict PPT. -/
theorem isPPT_honestIPAKProver (k₀ : ℕ) : (F.honestIPAKProver k₀).IsPPT := by
  have _ := decIPAKHonestState.computableInPolyTime
  have _ := F.computableInPolyTime_honestCrossTermsAux
    (enc := encProd encUnary (encProd F.encDesc encBits)) (d := fun p => p.2.1)
    (s := fun p => decIPAKHonestState.decode p.2.2) (by realize_ppt) (by realize_ppt) k₀
  have _ := F.computableInPolyTime_honestNextState
    (enc := encProd encUnary (encProd F.encDesc (encProd encBits encNat))) (d := fun p => p.2.1)
    (s := fun p => decIPAKHonestState.decode p.2.2.1) (x := fun p => p.2.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) k₀
  have hnext : (fun p : ℕ × F.Desc × List Bool × ℕ => (F.honestIPAKProver k₀).nextState p.1 p.2) =
      fun p => return F.honestNextState p.2.1 k₀ (decIPAKHonestState.decode p.2.2.1) p.2.2.2 := by
    funext ⟨_, _, _, _⟩
    rfl
  refine ⟨by realize_ppt [honestIPAKProver, honestCommitAux], by realize_ppt [honestIPAKProver],
    ?_, by realize_ppt [honestIPAKProver]⟩
  rw [hnext]
  realize_ppt

private theorem honestIPAKProver_run_eq_one (k₀ n : ℕ) (d : F.Desc) :
    ∀ (r : ℕ), r ≤ k₀ → ∀ (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ r))
      (w : IPAWitness (ZMod (F.order d)) (2 ^ r)),
      (F.ipaKRunPMF (F.honestIPAKProver k₀) n d r gens (ipaCommit gens w)
        (encIPAKHonestState (IPAKHonestState.ofTyped F d r gens w))) true = 1
  | 0, _, gens, w => by
    simp only [ipaKRunPMF, honestIPAKProver, ProbComp.eval_pure, decIPAKHonestState.decode_enc,
      IPAKHonestState.ofTyped, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hex : ∃ w' : IPAWitness (ZMod (F.order d)) (2 ^ 0),
        w'.toWord = ⟨w.toWord.a, w.toWord.b⟩ ∧ ipaCommit gens w' = ipaCommit gens w := ⟨w, rfl, rfl⟩
    simp only [hex, decide_true, PMF.pure_apply, ↓reduceIte]
  | r + 1, hr, gens, w => by
    rw [ipaKRunPMF]
    set s := IPAKHonestState.ofTyped F d (r + 1) gens w
    have hrm : ((F.honestIPAKProver k₀).roundMsg n (d, encIPAKHonestState s)).eval =
        PMF.pure ⟨F.honestCrossTermsAux d k₀ s, encIPAKHonestState s⟩ := by
      simp only [honestIPAKProver, ProbComp.eval_pure, decIPAKHonestState.decode_enc]
    have hns : ∀ x : (ZMod (F.order d))ˣ, ((F.honestIPAKProver k₀).nextState n
        (d, encIPAKHonestState s, (x : ZMod (F.order d)).val)).eval =
        PMF.pure (F.honestNextState d k₀ s (x : ZMod (F.order d)).val) := fun x => by
      simp only [honestIPAKProver, ProbComp.eval_pure, decIPAKHonestState.decode_enc]
    have hstep : ∀ x : (ZMod (F.order d))ˣ, (F.ipaKRunPMF (F.honestIPAKProver k₀) n d r
        (ipaFoldGenerators gens x) (ipaFoldTarget (ipaCommit gens w) (ipaCrossTerms gens w) x)
        (F.honestNextState d k₀ s (x : ZMod (F.order d)).val)) true = 1 := fun x => by
      rw [F.honestNextState_ofTyped d k₀ r hr gens w x, ← ipaCommit_fold gens w x]
      exact honestIPAKProver_run_eq_one k₀ n d r (by omega) _ _
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hrm, PMF.pure_bind, hns]
    rw [F.honestCrossTermsAux_ofTyped d k₀ r hr gens w,
      (F.roundOfWord?_eq_some_iff d _ _).mpr rfl]
    simp only [PMF.bind_apply, hstep, mul_one, PMF.tsum_coe]

/-- **Completeness of `honestIPAKProver k₀`**: the honest prover accepts with probability `1`
and yields extraction bound `1 - geomFour k₀ * (12 / (m - 1) + 4 / 2 ^ n)` for order `≥ m ≥ 2`. -/
theorem honestIPAKProver_completeness (setup : ℕ → PMF F.Desc) (k₀ n : ℕ) :
    Game.succProbability (F.ipaKAcceptGame setup k₀ (F.honestIPAKProver k₀) n) = 1 ∧
      ∀ {m : ℕ}, 2 ≤ m → (∀ d ∈ (setup n).support, m ≤ F.order d) →
        1 - (geomFour k₀ : ℝ) * (12 / ((m : ℝ) - 1) + 4 / (2 : ℝ) ^ n) ≤
          (Game.succProbability (F.ipaKExtractSuccGame setup k₀ (F.honestIPAKProver k₀) n) : ℝ) +
            (Game.succProbability
              (F.ipaKExtractFailGame setup k₀ (F.honestIPAKProver k₀) n) : ℝ) := by
  have hacc : Game.succProbability (F.ipaKAcceptGame setup k₀ (F.honestIPAKProver k₀) n) = 1 := by
    rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_one]
    simp only [ipaKAcceptGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine le_antisymm (PMF.coe_le_one _ _) (Probability.PMF.le_bind_apply_on_support _ fun d _ =>
      Probability.PMF.le_bind_apply_on_support _ fun gw hgw => ?_)
    obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d (2 ^ k₀) hgw
    let w₀ : IPAWitness (ZMod (F.order d)) (2 ^ k₀) := ⟨fun _ => 1, fun _ => 1⟩
    have hwrep : List.replicate (2 ^ k₀) 1 = w₀.toWord.a := List.ext_getElem
      (by simp [IPAWitness.toWord]) fun _ _ _ => by
        simp only [List.getElem_replicate, w₀, IPAWitness.toWord, List.getElem_ofFn]
        rw [← Nat.cast_one (R := ZMod (F.order d)), ZMod.val_natCast_of_lt (F.prime_order d).one_lt]
    have hcomEval : ((F.honestIPAKProver k₀).commit n (d, gens.toWord F d)).eval =
        PMF.pure ⟨F.encode d (ipaCommit gens w₀),
          encIPAKHonestState (IPAKHonestState.ofTyped F d k₀ gens w₀)⟩ := by
      have hAux : F.honestCommitAux d (2 ^ k₀) (gens.toWord F d) w₀.toWord.a w₀.toWord.a =
          F.encode d (ipaCommit gens w₀) := F.honestCommitAux_toWord d gens w₀
      dsimp only [honestIPAKProver]
      rw [ProbComp.eval_pure, hwrep, hAux]
      rfl
    simp only [hcomEval, PMF.pure_bind, (F.gensOfWord?_eq_some_iff d (2 ^ k₀) _ _).mpr rfl,
      (F.carrierOfWord?_eq_some_iff d _ _).mpr rfl]
    exact (F.honestIPAKProver_run_eq_one k₀ n d k₀ le_rfl gens w₀).ge
  refine ⟨hacc, fun hm2 hm => ?_⟩
  have hpow := F.pow_succProbability_ipaKAcceptGame_le setup k₀ (F.honestIPAKProver k₀) hm2 hm
  rw [hacc, NNReal.coe_one, one_pow] at hpow
  linarith

/-- **Asymptotic completeness of extracted witnesses under `DiscreteLog`**: `honestIPAKProver k₀`
succeeds in PPT witness extraction with probability `1 - ν n` for negligible `ν`. -/
theorem DiscreteLog.honestIPAKProver_extractSucc_ge {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) (k₀ : ℕ) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n, 1 - (ν n : ℝ) ≤
        (Game.succProbability (F.ipaKExtractSuccGame setup k₀ (F.honestIPAKProver k₀) n) : ℝ) := by
  obtain ⟨ν, hν, hbound⟩ := DiscreteLog.succProbability_ipaKAcceptGame_pow_le hDL k₀
    (F.isPPT_honestIPAKProver k₀)
  refine ⟨ν, hν, fun n => ?_⟩
  have hn := hbound n
  rw [(F.honestIPAKProver_completeness setup k₀ n).1, NNReal.coe_one, one_pow] at hn
  linarith

/-- **Sharpness at `q ≤ 7`**: for every `k₀ ≥ 1` and every prover `P`, witness extraction using
`4` distinct squared challenges succeeds with probability `0` over any setup whose supported groups
have order at most `7` (there are at most `(7 - 1) / 2 = 3 < 4` nonzero squares in `ZMod q`). -/
theorem ipaKExtractSuccGame_eq_zero_of_order_le_seven (setup : ℕ → PMF F.Desc) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (P : F.IPAKProver) (n : ℕ) (hq : ∀ d ∈ (setup n).support, F.order d ≤ 7) :
    Game.succProbability (F.ipaKExtractSuccGame setup k₀ P n) = 0 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk₀
  rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero]
  simp only [ipaKExtractSuccGame, ipaKTreeExtract, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
  refine le_antisymm (Probability.PMF.bind_apply_le_on_support _ fun d hd =>
    Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_) zero_le
  dsimp only [ipaKForkSubtree]
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
    Probability.PMF.bind_apply_le_on_support _ fun xs _ => ?_
  rw [allFourSquaresDistinct_false_of_le_seven (F.prime_order d) (hq d hd) xs]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_apply]
  split_ifs with h
  · rcases of_decide_eq_true h.symm with ⟨_, _, _, _, hnone, _⟩
    simp only [Option.elim_none] at hnone
    cases hnone
  · exact le_rfl

end InteractiveKRoundProver

end Cslib.Crypto.PrimeOrderGroupFamily
