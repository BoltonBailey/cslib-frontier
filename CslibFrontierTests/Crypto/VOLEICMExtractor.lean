/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.VOLE.Circuit
import CslibFrontier.Crypto.Protocols.VOLE.Concrete
import CslibFrontier.Crypto.Protocols.VOLE.ICMExtractor
import CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor
import CslibFrontier.Crypto.Protocols.VOLE.RingMAC
import CslibFrontier.Foundations.Data.ZMod.PolynomialRoots
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# VOLE ICM, KOS, RO extractor, and concrete-security tests
-/

set_option linter.privateModule false

/-! ## Finite checks for bidirectional two-block leaf commitments -/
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

/-!
## Ordinary-module clients and edge-case audits for `VOLE.KOSExtractor`

1. **Zero, one, and two-opening edge cases:** exercises `kosExtract_nil`,
   `kosExtract_singleton_of_eq`, `not_hasKOSBadTriple_of_length_le_two`, and
   `kosExtract_eval_eq_of_not_hasKOSBadTriple` without unfolding `kosExtract`, plus exact zero
   failure measure (`0.choose 3 = 1.choose 3 = 2.choose 3 = 0`).
2. **Nontrivial 4-opening collinear recovery and 3-opening failure witness over `ZMod 5`:** uses
   `KOSLine.eq_of_eval_eq` and `kosAffineDefect_eq_zero_of_eval_eq` through the public interface to
   verify exact recovery of a 4-point VOLE line and explicit extraction of a nonzero affine defect
   via `kosFailureWitness` under a colliding seed, alongside the `1 / 5` probability bound.
3. **Concrete characteristic-two `BinaryField 4` (`GF(16)`) client:** instantiates
   `toOuterMeasure_kosExtract_graph_failure_le` with FAEST's fixed-length Horner polynomial hash
   `coeffPolyHashLinear` (`isUniversalHash_coeffPolyHash`), proving the concrete bound
   `((n - 1 : ℝ≥0∞) / 16) * (responses.length.choose 3)`.
-/

section

namespace CslibFrontierTests.Crypto.VOLEKOSExtractor

open Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Linear inner-product hash `(s₀, s₁) ↦ (v ↦ s₀ * v₀ + s₁ * v₁)` over `ZMod 5`. -/
private def dotHash (s : Fin 2 → ZMod 5) : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 where
  toFun v := s 0 * v 0 + s 1 * v 1
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem isUniversalHash_dotHash :
    IsUniversalHash (PMF.uniformOfFintype (Fin 2 → ZMod 5))
      (fun s v => dotHash s v) ((1 : ℝ≥0∞) / 5) := by
  have hbound : ((5 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 2 → ZMod 5) = (1 : ℝ≥0∞) / 5 := by
    rw [show Fintype.card (Fin 2 → ZMod 5) = 25 by decide, Nat.cast_ofNat, Nat.cast_ofNat]
    exact (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  rw [← hbound]
  refine IsUniversalHash.of_card_le fun x y hxy => ?_
  revert x y
  decide

/-! ## 1. Zero, one, and two-opening edge cases -/

-- Zero openings return `⟨0, 0⟩` via `kosExtract_nil`.
example :
    kosExtract (dotHash ![1, 0]) ([] : List (ZMod 5 × (Fin 2 → ZMod 5))) ⟨1, 2⟩ = ⟨0, 0⟩ :=
  kosExtract_nil _ _

-- One accepted opening returns the constant line `⟨0, q₀⟩`, which evaluates to `q₀` at `Δ₀`.
example :
    let q₀ : Fin 2 → ZMod 5 := ![3, 4]
    let line := kosExtract (dotHash ![1, 0]) [((2 : ZMod 5), q₀)] ⟨0, 3⟩
    line = ⟨0, q₀⟩ ∧ line.eval (2 : ZMod 5) = q₀ := by
  refine ⟨kosExtract_singleton_of_eq (by decide), ?_⟩
  rw [kosExtract_singleton_of_eq (by decide)]
  decide

-- Deterministic two-opening guarantee: on any response graph of length ≤ 2, every accepted opening
-- lies on `kosExtract` unconditionally (`not_hasKOSBadTriple_of_length_le_two`).
example (s : Fin 2 → ZMod 5) {responses : List (ZMod 5 × (Fin 2 → ZMod 5))}
    (hgraph : IsResponseGraph responses) (hlen : responses.length ≤ 2)
    (target : KOSLine (ZMod 5)) {p : ZMod 5 × (Fin 2 → ZMod 5)}
    (hp : p ∈ responses) (hhash : dotHash s p.2 = target.eval p.1) :
    (kosExtract (dotHash s) responses target).eval p.1 = p.2 :=
  kosExtract_eval_eq_of_not_hasKOSBadTriple (dotHash s) hgraph
    (not_hasKOSBadTriple_of_length_le_two (dotHash s) hlen) target hp hhash

-- On any response graph of length ≤ 2, `toOuterMeasure_kosExtract_graph_failure_le` gives exact
-- failure measure `0`.
example {responses : List (ZMod 5 × (Fin 2 → ZMod 5))}
    (hgraph : IsResponseGraph responses) (hlen : responses.length ≤ 2) :
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
      {s | ∃ (target : KOSLine (ZMod 5)) (p : ZMod 5 × (Fin 2 → ZMod 5)),
        p ∈ responses ∧ dotHash s p.2 = target.eval p.1 ∧
          (kosExtract (dotHash s) responses target).eval p.1 ≠ p.2} = 0 := by
  have hchoose : responses.length.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hle := toOuterMeasure_kosExtract_graph_failure_le isUniversalHash_dotHash hgraph
  rw [hchoose, Nat.cast_zero, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ## 2. Nontrivial 4-opening collinear client and 3-opening failure witness -/

private def sampleSlope : Fin 2 → ZMod 5 := ![2, 3]
private def sampleIntercept : Fin 2 → ZMod 5 := ![1, 4]

private def collinearFour : List (ZMod 5 × (Fin 2 → ZMod 5)) :=
  [(0, ![1, 4]), (1, ![3, 2]), (2, ![0, 0]), (3, ![2, 3])]

-- All four openings lie on `⟨sampleSlope, sampleIntercept⟩` (so every triple has zero defect and
-- `¬ HasKOSBadTriple` holds), and `KOSLine.eq_of_eval_eq` recovers the exact VOLE line without
-- unfolding `kosExtract`.
example :
    let s : Fin 2 → ZMod 5 := ![1, 1]
    let target : KOSLine (ZMod 5) := ⟨dotHash s sampleSlope, dotHash s sampleIntercept⟩
    kosExtract (dotHash s) collinearFour target = ⟨sampleSlope, sampleIntercept⟩ ∧
      ∀ p ∈ collinearFour, (kosExtract (dotHash s) collinearFour target).eval p.1 = p.2 := by
  dsimp only
  have hgraph : IsResponseGraph collinearFour := IsResponseGraph.of_nodup_fst (by decide)
  have honLine : ∀ p ∈ collinearFour,
      (⟨sampleSlope, sampleIntercept⟩ : KOSLine (Fin 2 → ZMod 5)).eval p.1 = p.2 := by
    intro p hp
    fin_cases hp <;> ext i <;> fin_cases i <;>
      simp only [KOSLine.eval, sampleSlope, sampleIntercept, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      decide
  have hnobad : ¬ HasKOSBadTriple (dotHash ![1, 1]) collinearFour := by
    rintro ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, _, _, _, hdef, _⟩
    exact hdef (kosAffineDefect_eq_zero_of_eval_eq
      (honLine p₀ hp₀) (honLine p₁ hp₁) (honLine p₂ hp₂))
  have heval : ∀ p ∈ collinearFour,
      (kosExtract (dotHash ![1, 1]) collinearFour
        ⟨dotHash ![1, 1] sampleSlope, dotHash ![1, 1] sampleIntercept⟩).eval p.1 = p.2 := by
    intro p hp
    refine kosExtract_eval_eq_of_not_hasKOSBadTriple (dotHash ![1, 1]) hgraph hnobad _ hp ?_
    have hp_line := congrArg (dotHash ![1, 1]) (honLine p hp).symm
    simpa [KOSLine.eval, map_add, map_smul] using hp_line
  refine ⟨KOSLine.eq_of_eval_eq (Δ₀ := (0 : ZMod 5)) (Δ₁ := (1 : ZMod 5)) (by decide) ?_ ?_, heval⟩
  · exact (heval (0, ![1, 4]) (by decide)).trans (honLine (0, ![1, 4]) (by decide)).symm
  · exact (heval (1, ![3, 2]) (by decide)).trans (honLine (1, ![3, 2]) (by decide)).symm

/-- Non-collinear 3-opening response graph `[(0, (0, 0)), (1, (1, 0)), (2, (0, 1))]`. -/
def nonCollinearThree : List (ZMod 5 × (Fin 2 → ZMod 5)) :=
  [(0, ![0, 0]), (1, ![1, 0]), (2, ![0, 1])]

theorem isResponseGraph_nonCollinearThree : IsResponseGraph nonCollinearThree :=
  IsResponseGraph.of_nodup_fst (by decide)

-- Under colliding seed `s = ![1, 2]`, all three openings hash onto `target = ⟨1, 0⟩`, yet their
-- `kosAffineDefect` is nonzero (`![4, 1] ≠ 0`), so `kosExtract` cannot evaluate to all three
-- openings (`kosAffineDefect_eq_zero_of_eval_eq`) and `kosFailureWitness` extracts a nonzero defect
-- in `ker (dotHash ![1, 2])` without unfolding `kosExtract`.
example :
    let s : Fin 2 → ZMod 5 := ![1, 2]
    let target : KOSLine (ZMod 5) := ⟨1, 0⟩
    ∃ (p : ZMod 5 × (Fin 2 → ZMod 5)) (hp : p ∈ nonCollinearThree)
      (hhash : dotHash s p.2 = target.eval p.1)
      (hfail : (kosExtract (dotHash s) nonCollinearThree target).eval p.1 ≠ p.2),
      let w := kosFailureWitness (dotHash s) isResponseGraph_nonCollinearThree hp hhash hfail
      kosAffineDefect w.p₀ w.p₁ w.p₂ ≠ 0 ∧ dotHash s (kosAffineDefect w.p₀ w.p₁ w.p₂) = 0 := by
  dsimp only
  let p₀ : ZMod 5 × (Fin 2 → ZMod 5) := (0, ![0, 0])
  let p₁ : ZMod 5 × (Fin 2 → ZMod 5) := (1, ![1, 0])
  let p₂ : ZMod 5 × (Fin 2 → ZMod 5) := (2, ![0, 1])
  have hdef_ne : kosAffineDefect p₀ p₁ p₂ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    revert h1
    simp only [kosAffineDefect, p₀, p₁, p₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    decide
  let line := kosExtract (dotHash ![1, 2]) nonCollinearThree ⟨1, 0⟩
  by_cases hf₀ : line.eval p₀.1 = p₀.2
  · by_cases hf₁ : line.eval p₁.1 = p₁.2
    · have hf₂ : line.eval p₂.1 ≠ p₂.2 := fun hf₂ =>
        hdef_ne (kosAffineDefect_eq_zero_of_eval_eq hf₀ hf₁ hf₂)
      refine ⟨p₂, by decide, by decide, hf₂, ?_⟩
      let w := kosFailureWitness (dotHash ![1, 2]) isResponseGraph_nonCollinearThree
        (p := p₂) (by decide) (by decide) hf₂
      exact ⟨w.defect_ne_zero, w.map_defect_eq_zero⟩
    · refine ⟨p₁, by decide, by decide, hf₁, ?_⟩
      let w := kosFailureWitness (dotHash ![1, 2]) isResponseGraph_nonCollinearThree
        (p := p₁) (by decide) (by decide) hf₁
      exact ⟨w.defect_ne_zero, w.map_defect_eq_zero⟩
  · refine ⟨p₀, by decide, by decide, hf₀, ?_⟩
    let w := kosFailureWitness (dotHash ![1, 2]) isResponseGraph_nonCollinearThree
      (p := p₀) (by decide) (by decide) hf₀
    exact ⟨w.defect_ne_zero, w.map_defect_eq_zero⟩

-- Over a uniform seed, extraction on `nonCollinearThree` (`|S| = 3`, `choose 3 3 = 1`) fails with
-- probability at most `1 / 5`.
example :
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
      {s | ∃ (target : KOSLine (ZMod 5)) (p : ZMod 5 × (Fin 2 → ZMod 5)),
        p ∈ nonCollinearThree ∧ dotHash s p.2 = target.eval p.1 ∧
          (kosExtract (dotHash s) nonCollinearThree target).eval p.1 ≠ p.2} ≤ (1 : ℝ≥0∞) / 5 := by
  simpa [nonCollinearThree] using
    toOuterMeasure_kosExtract_graph_failure_le isUniversalHash_dotHash
      isResponseGraph_nonCollinearThree

/-! ## 3. Concrete characteristic-two `BinaryField 4` (`GF(16)`) polynomial-hash client -/

/-- Concrete characteristic-two instantiation over `BinaryField 4` (`GF(16)`) using FAEST §4.2.1's
Horner polynomial hash `coeffPolyHashLinear`: on any response graph `responses` of width-`n` vectors
over `GF(16)`, KOS affine extraction fails with probability at most
`((n - 1 : ℝ≥0∞) / 16) * (responses.length.choose 3)`. -/
theorem binaryField_coeffPolyHash_kos_bound (n : ℕ)
    {responses : List (BinaryField 4 × (Fin n → BinaryField 4))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (BinaryField 4)).toOuterMeasure
      {k | ∃ (target : KOSLine (BinaryField 4)) (p : BinaryField 4 × (Fin n → BinaryField 4)),
        p ∈ responses ∧ coeffPolyHashLinear k n p.2 = target.eval p.1 ∧
          (kosExtract (coeffPolyHashLinear k n) responses target).eval p.1 ≠ p.2} ≤
      ((↑(n - 1) : ℝ≥0∞) / 16) * (responses.length.choose 3 : ℝ≥0∞) := by
  have hcard : (Fintype.card (BinaryField 4) : ℝ≥0∞) = 16 := by
    exact_mod_cast BinaryField.card (w := 4) (by decide)
  rw [← hcard]
  exact toOuterMeasure_kosExtract_graph_failure_le
    (H := fun k => coeffPolyHashLinear k n) (isUniversalHash_coeffPolyHash n) hgraph

/-- External `module` clients can unfold `IsResponseGraph`, construct it on lists with duplicate
identical openings (outside `IsResponseGraph.of_nodup_fst`), and eliminate `hgraph` directly. -/
example {F V : Type*} (responses : List (F × V)) (q₀ : Fin 2 → ZMod 5) :
    (IsResponseGraph responses ↔
        ∀ ⦃p₁⦄, p₁ ∈ responses → ∀ ⦃p₂⦄, p₂ ∈ responses → p₁.1 = p₂.1 → p₁.2 = p₂.2) ∧
      IsResponseGraph [((0 : ZMod 5), q₀), ((0 : ZMod 5), q₀)] ∧
      ¬ ([((0 : ZMod 5), q₀), ((0 : ZMod 5), q₀)].map Prod.fst).Nodup := by
  refine ⟨Iff.rfl, ?_, by simp⟩
  intro p₁ hp₁ p₂ hp₂ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rfl

end CslibFrontierTests.Crypto.VOLEKOSExtractor

end

/-!
## Clients for straight-line VOLEitH ROM extraction

Exercises `CslibFrontier.Crypto.Protocols.VOLE.ROExtractor` via an ordinary `module` import across
honest completeness (`voleithHonestGame_eq_pure_true`), verifier RO query bounds
(`isCostBounded_leaf_voleithVerifyROM`, `isCostBounded_fs_voleithVerifyROM`), concrete single-proof
and adaptive multi-verify knowledge soundness (`voleithKnowledgeSoundness_bound`,
`voleithMultiVerifyROM_sound_bound`) on a degree-1 linear VOLE check with `ε_rel = 1 / 2 ^ 3`, and
a numeric sanity check on `voleithKSBound` at `d = 11`, `comLen = 256`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.VOLEROExtractor

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open Cslib.OracleComp (IsCostBounded)
open scoped ENNReal NNReal

/-! ## 1. Toy linear `leaf_hash::shake` VOLE check, completeness, and concrete soundness -/

/-- Projection relation `w 0 = stmt` on 2-bit witnesses. -/
private def toyRel (stmt : Bool) (w : BitString 2) : Bool :=
  decide (w 0 = stmt)

/-- Linear MAC pre-message: prover's bit-0 keys `pCols j 0` per VOLE tree depth `j : Fin d`. -/
private def toyMkPreMsg {d rowLen : ℕ} [NeZero rowLen] (pCols : Fin d → BitString rowLen)
    (_ _ : BitString rowLen) : Fin d → Bool :=
  fun j => pCols j 0

/-- Linear VOLE check: verifies `qCols j 0 ^^ (Δ_j && dCorr 0) = preMsg j ^^ (Δ_j && stmt)` for
every `j : Fin d`. -/
private def toyCheckRel {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (qCols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : Fin d → Bool) (delta : Fin (2 ^ d)) : Bool :=
  decide (∀ j : Fin d,
    xor (qCols j 0) ((BitString.equivFin d).symm delta j && dCorr 0) =
      xor (preMsg j) ((BitString.equivFin d).symm delta j && stmt))

private theorem xor_mac_bit_eq (p b u s : Bool) :
    xor (xor p (b && u)) (b && xor s u) = xor p (b && s) := by
  cases p <;> cases b <;> cases u <;> cases s <;> decide

private theorem bit_eq_of_xor_mac_neq {p q b u d0 s : Bool}
    (hneq : xor d0 u ≠ s)
    (heq : xor (xor q (b && u)) (b && d0) = xor p (b && s)) :
    b = xor p q := by
  cases p <;> cases q <;> cases b <;> cases u <;> cases d0 <;> cases s <;> simp_all

private theorem toyCheckRel_complete {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (w : BitString rowLen) (hw : w 0 = stmt) (pCols : Fin d → BitString rowLen)
    (u : BitString rowLen) (delta : Fin (2 ^ d)) :
    toyCheckRel stmt
      (fun j => pCols j + fun k => (BitString.equivFin d).symm delta j * u k)
      (w + u) (toyMkPreMsg pCols u (w + u)) delta = true := by
  unfold toyCheckRel toyMkPreMsg
  refine decide_eq_true fun j => ?_
  simpa [Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and, hw] using
    xor_mac_bit_eq (pCols j 0) ((BitString.equivFin d).symm delta j) (u 0) stmt

private theorem toyCheckRel_sound_error {d rowLen : ℕ} [NeZero rowLen]
    (decWit : BitString rowLen → BitString 2)
    (hdec0 : ∀ x, decWit x 0 = x 0) :
    VOLEITHSoundnessError (d := d) (rowLen := rowLen) decWit id toyRel toyCheckRel
      ((1 : ℝ≥0) / (2 ^ d : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hfalse
  let pCols := (FAEST.convertExpandedRows d rows).columns
  let u := (FAEST.convertExpandedRows d rows).u
  let delta₀ : Fin (2 ^ d) := BitString.equivFin d fun j => xor (preMsg j) (pCols j 0)
  have hneq0 : xor (dCorr 0) (u 0) ≠ stmt := by
    simp only [toyRel, hdec0, Pi.add_apply, Bool.add_eq_xor, decide_eq_false_iff_not] at hfalse
    exact hfalse
  have hsub :
      {delta : Fin (2 ^ d) |
        toyCheckRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns
          dCorr preMsg delta = true} ⊆ {delta₀} := by
    intro delta hmem
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hmem ⊢
    simp only [toyCheckRel, decide_eq_true_eq] at hmem
    apply (BitString.equivFin d).symm.injective
    funext j
    have hj := hmem j
    have hcorr := FAEST.convertExpandedRows_correlation rows delta j
    have hj0 : (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns j 0 =
        xor (pCols j 0) ((BitString.equivFin d).symm delta j && u 0) := by
      have h0 := congrFun hcorr 0
      simpa [pCols, u, Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and] using h0
    rw [hj0] at hj
    have hbit := bit_eq_of_xor_mac_neq hneq0 hj
    change (BitString.equivFin d).symm delta j =
      (BitString.equivFin d).symm (BitString.equivFin d fun j => xor (preMsg j) (pCols j 0)) j
    rw [Equiv.symm_apply_apply]
    exact hbit
  calc
    (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure
        {delta : Fin (2 ^ d) |
          toyCheckRel stmt
            (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns
            dCorr preMsg delta = true}
      ≤ (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure {delta₀} :=
          MeasureTheory.OuterMeasure.mono _ hsub
    _ = (((1 : ℝ≥0) / (2 ^ d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          simp [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem voleithKSBound_lt_one_of {d comLen Q_leaf Q_FS k num e : ℕ} {ε_rel : ℝ≥0}
    (hk : Q_leaf * (Q_leaf + 2 ^ d * Q_FS) ≤ 2 ^ k) (hcomp : k + 2 ≤ comLen)
    (h2 : Q_FS * num * 4 < 3 * 2 ^ e) (hε : ε_rel = (num : ℝ≥0) / (2 ^ e : ℝ≥0)) :
    (voleithKSBound d comLen Q_leaf Q_FS ε_rel : ℝ≥0∞) < 1 := by
  rw [ENNReal.coe_lt_one_iff]
  subst hε
  unfold voleithKSBound
  have hc : 2 ≤ comLen := by omega
  have h1 : Q_leaf * (Q_leaf + 2 ^ d * Q_FS) ≤ 2 ^ (comLen - 2) :=
    hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : (2 ^ comLen : ℝ≥0) = 4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
    have hnat : 2 ^ comLen = 4 * 2 ^ (comLen - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hc]
    have hcast : ((2 ^ comLen : ℕ) : ℝ≥0) = 4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
      exact_mod_cast hnat
    simpa [Nat.cast_pow] using hcast
  have hnum : ((Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))) /
      (2 ^ comLen : ℝ≥0) ≤ 1 / 4 := by
    rw [hpow, div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (pow_pos (by decide) _)))]
    have hc1 : (Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0)) ≤
        ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
      have h1' : ((Q_leaf * (Q_leaf + 2 ^ d * Q_FS) : ℕ) : ℝ≥0) ≤
          ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
        exact_mod_cast h1
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h1'
    calc
      (Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))
        ≤ ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := hc1
      _ = (1 / 4 : ℝ≥0) * (4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0)) := by ring
  have hfs : (Q_FS : ℝ≥0) * ((num : ℝ≥0) / (2 ^ e : ℝ≥0)) < 3 / 4 := by
    have hden_pos : (0 : ℝ≥0) < (2 ^ e : ℝ≥0) := pow_pos (by norm_num) _
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    have hcast : ((Q_FS * num * 4 : ℕ) : ℝ≥0) < ((3 * 2 ^ e : ℕ) : ℝ≥0) := by exact_mod_cast h2
    have hlt4 : (Q_FS : ℝ≥0) * (num : ℝ≥0) * 4 < (3 : ℝ≥0) * (2 ^ e : ℝ≥0) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    have h4 : (0 : ℝ≥0) < 4 := by norm_num
    calc
      (Q_FS : ℝ≥0) * (num : ℝ≥0)
        = ((Q_FS : ℝ≥0) * (num : ℝ≥0) * 4) / 4 := by ring
      _ < ((3 : ℝ≥0) * (2 ^ e : ℝ≥0)) / 4 := div_lt_div_of_pos_right hlt4 h4
      _ = 3 / 4 * (2 ^ e : ℝ≥0) := by ring
  calc
    ((Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))) / (2 ^ comLen : ℝ≥0) +
        (Q_FS : ℝ≥0) * ((num : ℝ≥0) / (2 ^ e : ℝ≥0))
      < (1 / 4 : ℝ≥0) + 3 / 4 := add_lt_add_of_le_of_lt hnum hfs
    _ = 1 := by norm_num

/-- Honest completeness at `d = 3`, `comLen = 128`, `rowLen = 2`. -/
example :
    ((ProbOracleComp.runWith
      (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
        (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
        (Chal := Fin (2 ^ 3)))
      (voleithHonestGame (id : BitString 2 → BitString 2) (id : BitString 2 → BitString 2) id
        toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true (fun _ => true))
      ([], [])).map Prod.fst) = PMF.pure true :=
  voleithHonestGame_eq_pure_true id id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true
    (fun _ => true) fun pCols u delta =>
      toyCheckRel_complete true (fun _ => true) rfl pCols u delta

/-- Verifier RO query budgets: `2 ^ 3 - 1 = 7` leaf queries and `1` FS query. -/
example (stmt : Bool) (prf : VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)) :
    IsCostBounded (Sum.elim (fun _ => 0) voleithLeafCost)
      (voleithVerifyROM (d := 3) (sdLen := 2) (Chal := Fin (2 ^ 3))
        id id toyCheckRel stmt prf) 7 ∧
    IsCostBounded (Sum.elim (fun _ => 0) voleithFSCost)
      (voleithVerifyROM (d := 3) (sdLen := 2) (Chal := Fin (2 ^ 3))
        id id toyCheckRel stmt prf) 1 := by
  refine ⟨?_, ?_⟩
  · simpa using isCostBounded_leaf_voleithVerifyROM (d := 3) (sdLen := 2) (Chal := Fin (2 ^ 3))
      id id toyCheckRel stmt prf
  · exact isCostBounded_fs_voleithVerifyROM (d := 3) (sdLen := 2) (Chal := Fin (2 ^ 3))
      id id toyCheckRel stmt prf

/-- Concrete single-proof knowledge soundness for `toyCheckRel` (`d = 3`, `comLen = 128`,
`ε_rel = 1 / 8`, prover budgets `Q_leaf = 8`, `Q_FS = 1`): `voleithKSBound < 1`. -/
example
    (P : ProbOracleComp (VOLEITHROSpec 3 2 128 2 Bool (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)
        (Fin (2 ^ 3)))
      (Bool × VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)))
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) voleithLeafCost) P 8)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) voleithFSCost) P 1) :
    (voleithKSFailurePMF id (id : BitString 2 → BitString 2) id toyRel toyCheckRel P) true <
      1 := by
  refine (voleithKnowledgeSoundness_bound (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
    id id id toyRel toyCheckRel (toyCheckRel_sound_error id fun _ => rfl) P hleaf hfs).trans_lt ?_
  exact voleithKSBound_lt_one_of (d := 3) (comLen := 128) (Q_leaf := 8 + (2 ^ 3 - 1))
    (Q_FS := 1 + 1) (k := 10) (num := 1) (e := 3) (ε_rel := (1 : ℝ≥0) / (2 ^ 3 : ℝ≥0))
    (by decide) (by decide) (by decide) (by simp)

/-- Concrete adaptive multi-verify knowledge soundness (`m = 2`, `Q_leaf = 8`, `Q_FS = 1`):
`voleithKSBound < 1`. -/
example
    (A : ProbOracleComp
      (VOLEITHMultiVerifySpec 3 2 128 2 Bool (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) (Fin (2 ^ 3))) Unit)
    (hm : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A 2)
    (hleaf : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost)) A 8)
    (hfs : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) A 1) :
    ((ProbOracleComp.runWith (voleithMultiVerifyHandler (d := 3) (sdLen := 2) (comLen := 128)
        (rowLen := 2) id id id toyRel toyCheckRel) A (([], []), false)).map
      fun (_, _, bad) => bad) true < 1 := by
  refine (voleithMultiVerifyROM_sound_bound (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
    id id id toyRel toyCheckRel (toyCheckRel_sound_error id fun _ => rfl)
    A hm hleaf hfs).trans_lt ?_
  exact voleithKSBound_lt_one_of (d := 3) (comLen := 128) (Q_leaf := 8 + 2 * (2 ^ 3 - 1))
    (Q_FS := 1 + 2) (k := 12) (num := 1) (e := 3) (ε_rel := (1 : ℝ≥0) / (2 ^ 3 : ℝ≥0))
    (by decide) (by decide) (by decide) (by simp)

/-- Numeric sanity check on `voleithKSBound` at `d = 11`, `comLen = 256` (illustrative arithmetic
evaluation, not an ACT parameter tuple or concrete `VOLEITHSoundnessError` instance). -/
example :
    (voleithKSBound 11 256 (2 ^ 12 + 1 * (2 ^ 11 - 1)) (2 ^ 6 + 1)
      ((9 : ℝ≥0) / (2 ^ 128 : ℝ≥0)) : ℝ≥0∞) < 1 := by
  have hk : (2 ^ 12 + 1 * (2 ^ 11 - 1)) * ((2 ^ 12 + 1 * (2 ^ 11 - 1)) + 2 ^ 11 * (2 ^ 6 + 1)) ≤
      2 ^ 30 := by decide
  have h2 : (2 ^ 6 + 1) * 9 * 4 < 3 * 2 ^ 128 :=
    (by decide : (2 ^ 6 + 1) * 9 * 4 < 3 * 2 ^ 11).trans_le
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by decide : 11 ≤ 128)))
  exact voleithKSBound_lt_one_of (d := 11) (comLen := 256) (Q_leaf := 2 ^ 12 + 1 * (2 ^ 11 - 1))
    (Q_FS := 2 ^ 6 + 1) (k := 30) (num := 9) (e := 128)
    (ε_rel := (9 : ℝ≥0) / (2 ^ 128 : ℝ≥0)) hk (by decide) h2 (by simp only [Nat.cast_ofNat])


end CslibFrontierTests.Crypto.VOLEROExtractor

/-!
## Concrete-Security Tests for Field, Circuit, and Ring VOLE-ZK

Exercises numerical parameter instantiations, mixture and union bounds, zero-knowledge view
simulation, Damgård–Jurik and power-of-two composite rings, and tight non-vacuity refutations
across:

1. `VOLE.Concrete` (`2 ^ 127 - 1` prime field, `ZMod 7` mixture bound `19 / 49`, adaptive masked
   check `0`-error view simulation on `4 * 4 = 16` in `ZMod 17`, and exact `2 / 7` refutation of
   `< 1 / 7` over nontrivial `Within`),
2. `VOLE.Circuit` (`ZMod 17` mixture bound `49 / 289`, `ZMod 17` circuit view simulation,
   and `ZMod 7` cheating-prover refutation of `< 1 / 7` restricted to false-statement `Within`),
   and
3. `VOLE.RingMAC` (`ZMod (2 ^ 64)` `1 / 2` opening soundness with `< 1 / 4` composite
   non-vacuity refutation, `n = 1` non-forgery honesty witness, Damgård–Jurik `(7 * 11) ^ 2`
   `1 / 7` & `2 / 7` bounds with `ringMacGap` refutations, and `ZMod (2 ^ 32)` `0`-error view
   simulation).
-/
namespace CslibFrontierTests.Crypto.VOLEConcrete

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. Field VOLE multiplication checks, union bounds, and tight `2 / |F|` refutation -/

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : 2 ^ 127 - 1 ≤ Fintype.card F)
    {Adversary Resource S : Type}
    (strategy : Adversary → ∀ (_ : ℕ), VOLEMulAdv F S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => voleMulCheckGame (strategy A κ)) Within
      (fun _ _ => (2 : ℝ≥0) / (2 ^ 127 - 1)) := by
  intro κ r A hw
  have h := voleMulCheck_succWithin (F := fun _ => F) strategy Within κ r A hw
  have hpos : (0 : ℝ≥0) < 2 ^ 127 - 1 := by norm_num
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hF))

example :
    ¬ Game.SuccWithin
      (fun (A : VOLEMulAdv (ZMod 7) Unit) (_ : ℕ) => voleMulCheckGame A)
      (fun _ (r : ℕ) _ => r ≤ 1) (fun κ _ => (1 : ℝ≥0) / (κ + 7)) :=
  not_voleMulCheck_succWithin_lt (F := fun _ => ZMod 7) (fun A _ => A)
    (fun _ (r : ℕ) _ => r ≤ 1) (fun κ _ => (1 : ℝ≥0) / (κ + 7)) (κ₀ := 0) (r₀ := 1)
    (voleTwoRootAdv (ZMod 7)) (by omega) rfl (by
      rw [ZMod.card]; norm_num)

example {Resource Aux View : Type}
    (V : Aux → ProbOracleComp (voleReceiverSpec (ZMod 17) 4)
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec (ZMod 17) 4))
        (maskedMulCheckSpec (ZMod 17) (Fin 1) 3) View))
    (z : Aux)
    (Within : ℕ → Resource → (∀ _ : ℕ, (ZMod 17 × (Fin 4 → ZMod 17)) ×
      Transcript (maskedMulCheckSpec (ZMod 17) (Fin 1) 3) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (maskedMulCheckReceiverView (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1)
        (fun _ => 2) V ![4, 4, 16] z).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (maskedMulCheckReceiverSimulate
        (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1) (fun _ => 2) V z >>= D κ))
      Within (fun _ _ => 0) :=
  maskedMulCheck_indistinguishableWithin (F := fun _ => ZMod 17) (ι := fun _ => Fin 1)
    (fun _ _ => (0 : Fin 3)) (fun _ _ => 1) (fun _ _ => 2) (fun _ => V)
    (fun _ => ![4, 4, 16]) z (fun _ i => by fin_cases i; decide) Within

/-! ### 2. Arithmetic-circuit VOLE soundness, privacy, and non-vacuity over `ZMod 17` / `ZMod 7` -/

example {Adversary Resource α : Type} {p k m : ℕ}
    (C : Circuit (arithSignature (ZMod 17)) (p + k) m)
    (strategy : Adversary → ∀ (_ : ℕ), VOLECircuitAdv (ZMod 17) C α)
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, C.eval (arithInterpretation (ZMod 17))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin (fun A κ => voleCircuitCheckGame C (strategy A κ)) Within
      (fun _ _ => (49 : ℝ≥0) / 289) := by
  intro κ r A hw
  have h := voleCircuit_succWithin_mixture (F := fun _ => ZMod 17) (fun _ => C)
    strategy Within hfalse κ r A hw
  dsimp only at h
  rw [ZMod.card, Nat.cast_ofNat] at h
  have hle : (17 : ℝ≥0)⁻¹ ≤ 1 := by rw [← NNReal.coe_le_coe]; simp; norm_num
  refine h.trans_eq (NNReal.coe_injective ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
    NNReal.coe_sub hle, NNReal.coe_ofNat]
  norm_num

example {Resource Aux View : Type}
    (V : Aux → ProbOracleComp
      (voleReceiverSpec (ZMod 17) (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1))
      (VerifierStrategy (ProbOracleComp
        (voleReceiverSpec (ZMod 17) (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1)))
        (circuitCheckSpec (voleCircuitSquare (ZMod 17))) View))
    (z : Aux)
    (Within : ℕ → Resource →
      (∀ _ : ℕ, (ZMod 17 ×
        (Fin (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1) → ZMod 17)) ×
        Transcript (circuitCheckSpec (voleCircuitSquare (ZMod 17))) × View →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (circuitReceiverView (voleCircuitSquare (ZMod 17))
        (fun _ => 4, fun _ => 16) V Fin.elim0 z).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (circuitReceiverSimulate (voleCircuitSquare (ZMod 17))
        (fun _ => 4, fun _ => 16) V z >>= D κ))
      Within (fun _ _ => 0) :=
  circuitReceiver_indistinguishableWithin (F := fun _ => ZMod 17)
    (fun _ => voleCircuitSquare (ZMod 17)) (fun _ => (fun _ => 4, fun _ => 16))
    (fun _ => V) (fun _ => Fin.elim0) z
    (fun _ => funext fun i => by fin_cases i; decide) Within

example :
    ¬ Game.SuccWithin
      (fun (A : VOLECircuitAdv (ZMod 7) (voleCircuitSquare (ZMod 7)) Unit) (_ : ℕ) =>
        voleCircuitCheckGame (voleCircuitSquare (ZMod 7)) A)
      (fun _ (_ : Unit) A => ¬ ∃ w, (voleCircuitSquare (ZMod 7)).eval
        (arithInterpretation (ZMod 7)) (Fin.append A.statement.1 w) = A.statement.2)
      (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_voleCircuit_succWithin_lt (F := fun _ => ZMod 7) (fun A _ => A)
    (fun _ (_ : Unit) A => ¬ ∃ w, (voleCircuitSquare (ZMod 7)).eval
      (arithInterpretation (ZMod 7)) (Fin.append A.statement.1 w) = A.statement.2)
    (fun _ _ => (1 : ℝ≥0) / 7) (κ₀ := 0) (r₀ := ())
    (voleCircuitCheatAdv (ZMod 7))
    (by simpa only [voleCircuitCheatAdv_statement] using voleCircuitSquare_false (ZMod 7))
    rfl (by rw [ZMod.card]; norm_num)

/-! ### 3. Composite rings `ZMod (2 ^ 64)` and Damgård–Jurik `(7 * 11) ^ 2` -/

private lemma minFac_two_pow_64 : Nat.minFac (2 ^ 64) = 2 := by
  have hdvd : 2 ∣ 2 ^ 64 := dvd_pow_self 2 (by norm_num)
  exact le_antisymm (Nat.minFac_le_of_dvd (le_refl 2) hdvd)
    (Nat.minFac_prime (by norm_num)).two_le

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger (2 ^ 64) k)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame (2 ^ 64) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro κ r A hw
  have h := ringVerifyOpening_succWithin (n := fun _ => 2 ^ 64) (k := fun _ => k)
    forger Within κ r A hw
  dsimp only at h
  rwa [minFac_two_pow_64] at h

example :
    Game.succProbability (ringVerifyOpeningGame 1 1 (ringOpeningGapForger 1 1 0 0)) = 0 := by
  have hne : ¬ (ringOpeningGapForger 1 1 0 0).x' ≠ (ringOpeningGapForger 1 1 0 0).x := by
    push Not
    funext i
    exact Subsingleton.elim _ _
  rw [ringVerifyOpeningGame]
  simp only [hne, false_and, decide_false]
  rw [show (fun _ : ZMod 1 => false) = Function.const _ false from rfl, PMF.map_const,
    Game.succProbability, PMF.pure_apply]
  simp

example :
    ¬ Game.SuccWithin
      (fun A (_ : ℕ) => ringVerifyOpeningGame (2 ^ 64) 1 A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) :=
  not_ringVerifyOpening_succWithin_lt (n := fun _ => 2 ^ 64) (k := fun _ => 1) (fun A _ => A)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) (κ₀ := 0) (r₀ := ()) 0 0
    (by norm_num) (ringOpeningGapForger (2 ^ 64) 1 0 0) trivial rfl (by
      rw [minFac_two_pow_64]
      norm_num)

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger ((7 * 11) ^ 2) k)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame ((7 * 11) ^ 2) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 7) :=
  ringVerifyOpening_inv_prime_succWithin (p := fun _ => 7) (q := fun _ => 11) (ζ := fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    forger Within

example {Adversary Resource S : Type}
    (strategy : Adversary → ∀ (_ : ℕ), RingMulAdv ((7 * 11) ^ 2) S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringMulCheckGame (strategy A κ)) Within
      (fun _ _ => (2 : ℝ≥0) / 7) :=
  ringMulCheck_inv_prime_succWithin (p := fun _ => 7) (q := fun _ => 11) (ζ := fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    strategy Within

example :
    ¬ Game.SuccWithin
      (fun (A : RingMulAdv ((7 * 11) ^ 2) Unit) (_ : ℕ) => ringMulCheckGame A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_ringMulCheck_succWithin_lt (n := fun _ => (7 * 11) ^ 2) (fun A _ => A)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) (κ₀ := 0) (r₀ := ())
    (by norm_num) (ringMulGapAdv ((7 * 11) ^ 2)) trivial rfl (by
      rw [Cslib.ForMathlib.Nat.minFac_mul_pow (p := 7) (q := 11) (ζ := 2) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
      norm_num)

example {Resource : Type} (m_x m_y m_z delta : ZMod (2 ^ 32))
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ZMod (2 ^ 32) × ZMod (2 ^ 32) × ZMod (2 ^ 32) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((PMF.uniformOfFintype (ZMod (2 ^ 32) × ZMod (2 ^ 32))).map
        (ringMulCheckView 6 m_x 7 m_y m_z delta)).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ((PMF.uniformOfFintype (ZMod (2 ^ 32) × ZMod (2 ^ 32))).map
        (ringMulCheckSimulate (6 * delta + m_x) (7 * delta + m_y) (42 * delta + m_z) delta)).bind
          fun v => ProbComp.eval (D κ v))
      Within (fun _ _ => 0) :=
  ringMulCheckView_indistinguishableWithin (R := fun _ => ZMod (2 ^ 32))
    (fun _ => 6) (fun _ => 7) (fun _ => 42) (fun _ => m_x) (fun _ => m_y) (fun _ => m_z)
    (fun _ => delta) (fun _ => by norm_num) Within

end CslibFrontierTests.Crypto.VOLEConcrete
