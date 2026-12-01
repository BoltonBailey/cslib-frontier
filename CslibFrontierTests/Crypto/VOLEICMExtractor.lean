/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.VOLE.ICMExtractor
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Finiteness

/-! # Finite checks for bidirectional two-block leaf commitments -/

set_option linter.privateModule false

namespace CslibFrontierTests.VOLEICMExtractor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.VOLE Cslib.OracleComp
open scoped ENNReal NNReal

private abbrev B := Fin 2048
private abbrev Z := Fin 4
private abbrev Bits := BitString 1
private abbrev R := ICMRequest 2 1 Bool B (Fin 2 → Bool)
private abbrev Proof := ICMProof 2 1 Bool Bool B (Fin 2 → Bool)

/-- Bit-zero linear MAC check, as in the sibling RO client. -/
private def params : ICMParameters 2 1 Bool Bool B (Fin 2 → Bool) Z Bits where
  x₀ := 0
  x₁ := 1
  hide := id
  expand k := fun _ => k
  decode := id
  rel stmt w := decide (w 0 = stmt)
  check stmt q corr m z := decide (∀ j,
    xor (q j 0) ((BitString.equivFin 2).symm z j && corr 0) =
      xor (m j) ((BitString.equivFin 2).symm z j && stmt))

private def request : R :=
  ⟨true, (fun i => if i = 0 then (3, 4) else (5, 6)), 0, fun _ => false⟩

private def partialTrace : ICMState Bool B := [(true, 0, 3), (false, 1, 6), (false, 0, 5)]
private def fullTrace : ICMState Bool B := (true, 1, 4) :: partialTrace

private theorem installs (q : RandomPermutation.PermQuery B) (v : B)
    (miss : RandomPermutation.cachedAnswer (icmTable partialTrace true) q = none)
    (fresh : v ∈ RandomPermutation.freshAnswers (icmTable partialTrace true) q)
    (edge : RandomPermutation.PermQuery.toCacheEntry ⟨q, v⟩ = (1, 4)) :
    (v, fullTrace) ∈ (icmMemoizeProg (true, q) partialTrace).support := by
  rw [icmMemoizeProg, PMF.mem_support_map_iff]
  refine ⟨(v, (1, 4) :: icmTable partialTrace true), ?_, by simp [miss, edge, fullTrace]⟩
  rw [RandomPermutation.answer_of_cachedAnswer_eq_none miss ⟨_, fresh⟩, PMF.mem_support_map_iff]
  exact ⟨v, (PMF.mem_support_uniformOfFinset_iff ..).mpr fresh, by simp [edge]⟩

-- Either direction installs the same missing edge (1,4), not (4,1). Before this step the
-- key cannot be recovered; afterwards the corrected witness is nonzero.
example : ((1 : B), fullTrace) ∈ (icmMemoizeProg (true, .inverse 4) partialTrace).support ∧
    ((4 : B), fullTrace) ∈ (icmMemoizeProg (true, .forward 1) partialTrace).support ∧
    extractKeyFromICMTrace partialTrace 0 1 (3, 4) = none ∧
    extractWitnessFromICMTrace params.expand id fullTrace 0 1 request 0 = true := by
  refine ⟨installs _ _ (by decide) ?_ rfl, installs _ _ (by decide) ?_ rfl, by decide⟩
  · exact RandomPermutation.mem_unusedDomain_iff.mpr (by decide)
  · exact RandomPermutation.mem_unusedRange_iff.mpr (by decide)

-- Splicing the first coordinate from one key and the second from another gives no opening.
example : extractKeyFromICMTrace fullTrace 0 1 (3, 6) = none := by decide

-- After one forward edge, a fresh inverse query has at most 1/2047 chance of a chosen input.
example : (icmMemoizeProg (true, .inverse (4 : B)) [(true, 0, 3)]).toOuterMeasure
    {r | r.1 = 1} ≤ (2047 : ℝ≥0∞)⁻¹ := by
  simpa [B] using icmMemoizeProg_fresh_answer_le [(true, (0 : B), 3)] (true, .inverse 4) 1
    (Q := 1) (by simp [B]) (by decide) (by decide)

-- With one old pair and two committed targets the (coarser) fresh collision bound is 2/2047.
example : (icmMemoizeProg (true, .forward (1 : B)) [(true, 0, 3)]).toOuterMeasure
    {r | r.1 ∈ [3, 4]} ≤ (2 : ℝ≥0∞) * (2047 : ℝ≥0∞)⁻¹ := by
  simpa [B] using icmMemoizeProg_fresh_targets_le [(true, (0 : B), 3)] (true, .forward 1) [3, 4]
    (Q := 1) (by simp [B]) (by decide) (by decide)

/-- For an invalid bit, any accepting challenge has a uniquely determined bit at each column. -/
private theorem sound : VOLEITHSoundnessError params.decode params.hide params.rel params.check
    (1 / 4) := by
  intro stmt rows corr m hbad
  let v := FAEST.convertExpandedRows 2 rows
  let z₀ := BitString.equivFin 2 fun j => xor (m j) (v.columns j 0)
  have hs : {z : Z | params.check stmt (FAEST.convertExpandedRows 2
      (FAEST.verifierRows rows (params.hide z))).columns corr m z = true} ⊆ {z₀} := by
    intro z hz
    apply (BitString.equivFin 2).symm.injective
    funext j
    simp only [z₀, Equiv.symm_apply_apply]
    change decide _ = true at hz
    have h := (of_decide_eq_true hz) j
    have e := congrFun (FAEST.convertExpandedRows_correlation rows z j) 0
    change (FAEST.convertExpandedRows 2 (FAEST.verifierRows rows z)).columns j 0 =
      xor (v.columns j 0) ((BitString.equivFin 2).symm z j && v.u 0) at e
    change xor ((FAEST.convertExpandedRows 2 (FAEST.verifierRows rows z)).columns j 0)
      ((BitString.equivFin 2).symm z j && corr 0) = xor _ _ at h
    rw [e] at h
    have hneq : xor (corr 0) (v.u 0) ≠ stmt := of_decide_eq_false hbad
    generalize m j = m' at *
    generalize v.columns j 0 = p' at *
    generalize (BitString.equivFin 2).symm z j = b at *
    generalize corr 0 = c at *
    generalize v.u 0 = u at *
    cases m' <;> cases p' <;> cases b <;> cases c <;> cases u <;> cases stmt <;> simp_all
  exact (MeasureTheory.OuterMeasure.mono _ hs).trans_eq (by
    simp [PMF.uniformOfFintype_apply])

-- Completeness is tested with nonconstant keys, a nonzero corrected witness, and all challenges.
example (law : PMF ((Bool → Equiv.Perm B) × (R → Z))) :
    icmHonestGame params id (fun v _ _ j => v j 0) false (fun i => decide (i = 0)) true
      (fun _ => true) law true = 1 := by
  rw [icmHonestGame_eq_pure_true]
  · simp
  · intro z
    let rows : Z → Bits := params.expand ∘ fun i => decide (i = 0)
    change decide _ = true
    apply decide_eq_true
    intro j
    have h := congrFun (FAEST.convertExpandedRows_correlation rows z j) 0
    change (FAEST.convertExpandedRows 2 (FAEST.verifierRows rows z)).columns j 0 = _ at h
    change xor ((FAEST.convertExpandedRows 2 (FAEST.verifierRows rows z)).columns j 0) _ = _
    rw [h]
    fin_cases z <;> fin_cases j <;> decide

private abbrev Spec := VOLEITHICMSpec 2 1 Bool Bool B (Fin 2 → Bool) Z
private abbrev Gates := ICMGateSpec 2 1 Bool Bool B (Fin 2 → Bool) Z Proof Bool

private abbrev World := ICMWorld 2 1 Bool Bool B (Fin 2 → Bool) Z

private abbrev budget (c f : ℕ) : ℕ ⊕ (IdealCipher.Query Bool B ⊕ R) → ℕ :=
  Sum.elim (fun _ : ℕ => 0) (Sum.elim (fun _ => c) (fun _ => f))

private theorem small : icmKSBound 2 (Fintype.card B) 16 2 (1 / 4) < 1 := by
  norm_num [icmKSBound, Fintype.card_fin]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

-- Budgets are on A alone. One verification adds at most eight cipher probes and one hash.
example (A : ProbOracleComp Spec Proof)
    (hc : IsCostBounded (budget 1 0) A 8) (hf : IsCostBounded (budget 0 1) A 1) :
    (ProbOracleComp.runWith (icmAuditHandler params) (icmSingleGame params A)
      (([], []), false)).toOuterMeasure {r | r.2.2 = true} < 1 := by
  apply (icmKnowledgeSoundness_bound params _ sound A (Q := 16) (F := 2) (by simp [B]) _ _).trans_lt
    small
  · exact icmSingleGame_cost params A 1 0 hc
  · exact icmSingleGame_cost params A 0 1 hf

private def honest : ProbOracleComp Spec Proof := liftRight (spec₁ := unifSpec)
  (icmProveLeafFS params id (fun v _ _ j => v j 0) false (fun i => decide (i = 0)) true
    (fun _ => true))

-- These bounds include the actual prover, not merely a program returning a preassembled proof.
example : IsCostBounded (budget 1 0) honest 8 ∧ IsCostBounded (budget 0 1) honest 1 := by
  constructor
  · exact (icmProveLeafFS_cost params _ _ _ _ _ _ 1 0).liftRight fun _ => le_rfl
  · exact (icmProveLeafFS_cost params _ _ _ _ _ _ 0 1).liftRight fun _ => le_rfl

-- Two FS attempts and 16 total IC probes still give a nontrivial multi-verification bound.
example (A : ProbOracleComp Gates Bool) (hc : IsCostBounded icmCipherCost A 16)
    (hf : IsCostBounded icmHashCost A 2) :
    (ProbOracleComp.runWith (icmAuditHandler params) A (([], []), false)).toOuterMeasure
      {r | r.2.2 = true} < 1 := by
  refine (icmMultiVerify_sound_bound params _ sound A (by simp [B]) hc hf).trans_lt ?_
  exact small

private def call (p : Proof) : ProbOracleComp Gates Bool :=
  liftRight (spec₁ := unifSpec) (icmVerifyCall params id p)

private theorem call_cipher (p : Proof) : IsCostBounded icmCipherCost (call p) 8 :=
  (icmVerifyCall_cost (Resp := Bool) params id p 1 0).liftRight fun q => by
    rcases q with _ | (_ | _) <;> rfl

private theorem call_hash (p : Proof) : IsCostBounded icmHashCost (call p) 1 :=
  (icmVerifyCall_cost (Resp := Bool) params id p 0 1).liftRight fun q => by
    rcases q with _ | (_ | _) <;> rfl

private def first : Proof := ⟨request, fun i => decide (i = 0)⟩

private def twice : ProbOracleComp Gates Bool := do
  let ok ← call first
  let next : Proof := if ok then first else ⟨{request with stmt := false}, fun _ => false⟩
  call next

-- The budgets also hold for actual clients: one precommitted proof and two adaptive verifications.
example : IsCostBounded icmCipherCost (icmSingleGame params (pure first)) 8 ∧
    IsCostBounded icmHashCost (icmSingleGame params (pure first)) 1 :=
  ⟨call_cipher first, call_hash first⟩

example : IsCostBounded icmCipherCost twice 16 ∧ IsCostBounded icmHashCost twice 2 :=
  ⟨(call_cipher first).bind fun _ => call_cipher _, (call_hash first).bind fun _ => call_hash _⟩

-- A prescribed pair with one cached block still pays for guessing its fresh block.
example : (runWith icmMemoizeProg (icmCommitLeaf (0 : B) 1 true) [(true, 0, 3)]).toOuterMeasure
    {r | r.1 = (3, 4)} ≤ (2047 : ℝ≥0∞)⁻¹ := by
  simpa [B] using icmCommitLeaf_guess_le [(true, (0 : B), 3)] true 0 1 (3, 4)
    (Q := 1) (by simp [B]) (by decide) (Or.inr (by decide))

-- A cold inverse probe projects to the library's exact (not forgetful) permutation sampler.
example (y : B) : (icmMemoizeProg (true, .inverse y) []).map (fun (b, u) => (b, icmTable u)) =
    IdealCipher.answer (true, .inverse y) (icmTable []) :=
  icmMemoizeProg_perKey _ _ icmStateInv_nil

-- Start fully cold: every sampled verifier result equals its cache check and the first FS
-- entry stores the empty pre-verification snapshot, not the later verifier edge trace.
example : ((runWith icmHandler (icmVerify params first) (([], []) : World)).map fun (ok, w) =>
    decide (ok = icmTranscriptVerify params w first ∧
      ((w.2.lookup first.request).map Prod.snd) = some [])) = PMF.pure true := by
  apply (PMF.map_eq_pure_iff (b := true)).mpr
  rintro ⟨ok, w⟩ h
  obtain ⟨he, z, hz⟩ := icmVerify_agrees_with_gate params ([], []) w first icmStateInv_nil ok h
  exact decide_eq_true ⟨he, by rw [hz]; rfl⟩

private def onReject (_ : Proof) (flag : Bool) := (false, flag)
private def onAccept (_ : Bits) (_ : Proof) (_ : Bool) := (true, true)
private def onChecked (w : Bits) (p : Proof) (_ : Bool) :=
  let valid := params.rel p.request.stmt w
  (valid, valid)

-- The two callbacks really differ on an invalid witness, and later calls can see their replies.
example : onAccept 0 first false ≠ onChecked 0 first false := by decide

example : (ProbOracleComp.runWith (icmVerifyGatedHandler params id onReject onAccept) twice
      (([], []), false)).toOuterMeasure {r | r.2.2 = true} ≤
    (ProbOracleComp.runWith (icmVerifyGatedHandler params id onReject onChecked) twice
      (([], []), false)).toOuterMeasure {r | r.2.2 = true} +
      icmKSBound 2 (Fintype.card B) 16 2 (1 / 4) := by
  apply toOuterMeasure_runWith_icmVerifyGatedHandler_le params _ sound id onReject
    onAccept onChecked _ twice (Q := 16) (F := 2) (by simp [B]) _ _ false _
  · intro w p l h
    change params.rel p.request.stmt w = true at h
    simp [onAccept, onChecked, h]
  · exact (call_cipher first).bind fun _ => call_cipher _
  · exact (call_hash first).bind fun _ => call_hash _

end CslibFrontierTests.VOLEICMExtractor
