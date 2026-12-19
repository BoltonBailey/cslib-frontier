/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Models.Indifferentiability
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Sponge and Hub Indifferentiability

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto` sponge indifferentiability:

* `witness_sponge_r4_c8_Q4`: random-transformation sponge upper bound `1 / 16 < 1` (`r = 4`,
  `c = 8`, `k = 1`, `Q = 4`), together with concrete `D := concreteSpongeRFDistinguisher` and
  `S := simSpongeRF 1 (spongeUnpad10Star 4)` (`simSpongeRF_queryBounded`).
* `witness_spongeRP_r4_c8_Q4`: random-permutation sponge upper bound `1 / 16 + 3 / 2048 < 1`
  (`r = 4`, `c = 8`, `k = 1`, `Q = 4`), together with concrete `D := concreteSpongeRPDistinguisher`
  and `S := simSpongeRP 1 (spongeUnpad10Star 4)` (`simSpongeRP_queryBounded`).
* Concrete checks for `spongePad10Star` / `spongeUnpad10Star`, `spongeDecodePos` suffix decoding
  and out-of-range rejection, and non-prefix-freeness of `spongePad10Star`.
* `witness_singleStage_prefixFreeMD_composition`, `witness_singleStage_sponge_composition`:
  external-`module` usability and non-vacuity checks for single-stage indifferentiability
  composition (`singleStage_prefixFreeMD_stopBitEncode_succProbability_le`,
  `singleStage_spongeRF_pad10star_succProbability_le`,
  `singleStage_spongeRP_pad10star_succProbability_le`, and
  `singleStage_composition_advantage_le_nnreal`) via a salted target-prediction game.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashIndifferentiability

open Cslib Cslib.Crypto Cslib.Crypto.Sponge Cslib.Crypto.PRF Cslib.RandomPermutation
  Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Non-vacuous sponge indifferentiability witnesses -/

private def concreteSpongeRFDistinguisher :
    ProbOracleComp
      (IndiffSpec (List Bool) (Fin 2 → BitString 4)
        (BitString 4 × BitString 8) (BitString 4 × BitString 8))
      Bool := do
  let h ← indiffQueryH ([] : List Bool)
  let y₁ ← indiffQueryP ((0 : BitString 4), (0 : BitString 8))
  let y₂ ← indiffQueryP (y₁.1 + h 1, y₁.2)
  return decide (h 0 = y₁.1 ∧ h 1 = y₂.1)

private theorem concreteSpongeRFDistinguisher_costBounded :
    IndiffDistinguisher.CostBounded (spongeRFCost (spongePad10Star 4) 1)
      concreteSpongeRFDistinguisher 4 := by
  let spec := IndiffSpec (List Bool) (Fin 2 → BitString 4)
    (BitString 4 × BitString 8) (BitString 4 × BitString 8)
  unfold concreteSpongeRFDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : (spongePad10Star 4 []).length + 1 + (1 + (1 + 0)) ≤ 4)
  exact (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
    (.inl [])).bind fun h =>
      (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
        (.inr (0, 0))).bind fun y₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
          (.inr (y₁.1 + h 1, y₁.2))).bind fun _ => .pure _ 0

private def concreteSpongeRPDistinguisher :
    ProbOracleComp
      (IndiffSpec (List Bool) (Fin 2 → BitString 4)
        (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
      Bool := do
  let h ← indiffQueryH ([] : List Bool)
  let y₁ ← indiffQueryP (.forward ((0 : BitString 4), (0 : BitString 8)))
  let x₂ ← indiffQueryP (.inverse y₁)
  return decide (h 0 = y₁.1 ∧ x₂ = (0, 0))

private theorem concreteSpongeRPDistinguisher_costBounded :
    IndiffDistinguisher.CostBounded (spongeRPCost (spongePad10Star 4) 1)
      concreteSpongeRPDistinguisher 4 := by
  let spec := IndiffSpec (List Bool) (Fin 2 → BitString 4)
    (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
  unfold concreteSpongeRPDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : (spongePad10Star 4 []).length + 1 + (1 + (1 + 0)) ≤ 4)
  exact (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
    (.inl [])).bind fun h =>
      (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
        (.inr (.forward (0, 0)))).bind fun y₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
          (.inr (.inverse y₁))).bind fun _ => .pure _ 0

/-- Concrete random-transformation sponge upper bound: Sponge RF with `pad10star`, rate `r = 4`,
capacity `c = 8` (`2^c = 256`), 2-block squeeze (`k = 1`), and budget `Q = 4` has
indifferentiability advantage at most `16 / 256 = 1 / 16 < 1`, instantiated at the concrete
distinguisher `concreteSpongeRFDistinguisher` and simulator `simSpongeRF 1 (spongeUnpad10Star 4)`
(`QueryBounded 1`). -/
theorem witness_sponge_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star 4) 1) 4) :
    (simSpongeRF (M := List Bool) (R := BitString 4) (C := BitString 8)
      1 (spongeUnpad10Star 4)).QueryBounded 1 ∧
      indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRF 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 ∧
      indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRF 1 (spongeUnpad10Star 4)) concreteSpongeRFDistinguisher ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h1 := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  have h2 := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1
    concreteSpongeRFDistinguisher 4 concreteSpongeRFDistinguisher_costBounded
  rw [card_bitString] at h1 h2
  norm_num at h1 h2
  exact ⟨simSpongeRF_queryBounded (M := List Bool) (R := BitString 4) (C := BitString 8)
    1 (spongeUnpad10Star 4), h1, h2, by norm_num⟩

/-- Concrete random-permutation sponge upper bound: Sponge RP over an invertible random permutation
on `BitString 4 × BitString 8` (`r = 4`, `c = 8`) with `pad10star`, 2-block squeeze (`k = 1`), and
budget `Q = 4` has indifferentiability advantage at most `1 / 16 + 3 / 2048 < 1`, instantiated at
`concreteSpongeRPDistinguisher` and simulator `simSpongeRP 1 (spongeUnpad10Star 4)`
(`QueryBounded 1`). -/
theorem witness_spongeRP_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star 4) 1) 4) :
    (simSpongeRP (M := List Bool) (R := BitString 4) (C := BitString 8)
      1 (spongeUnpad10Star 4)).QueryBounded 1 ∧
      indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRP 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 + 3 / 2048 ∧
      indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRP 1 (spongeUnpad10Star 4)) concreteSpongeRPDistinguisher ≤ 1 / 16 + 3 / 2048 ∧
      ((1 : ℝ) / 16 + 3 / 2048 < 1) := by
  have h1 := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  have h2 := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1
    concreteSpongeRPDistinguisher 4 concreteSpongeRPDistinguisher_costBounded
  rw [card_bitString, card_bitString] at h1 h2
  norm_num at h1 h2
  exact ⟨simSpongeRP_queryBounded (M := List Bool) (R := BitString 4) (C := BitString 8)
    1 (spongeUnpad10Star 4), by linarith, by linarith, by norm_num⟩

/-! ### Padding, decoding, and forward-lifting boundary checks -/

/-- `spongeUnpad10Star` inverts `spongePad10Star` on empty and multi-block bit strings, and
`spongePad10Star 4` is not prefix-free (`[true, false, false]` is a prefix of
`[true, false, false, true]` after padding). -/
example :
    spongeUnpad10Star 4 (spongePad10Star 4 []) = some [] ∧
    spongeUnpad10Star 4 (spongePad10Star 4 [true, false, true, true, false]) =
      some [true, false, true, true, false] ∧
    spongePad10Star 4 [true, false, false] <+:
      spongePad10Star 4 [true, false, false, true] := by
  refine ⟨(spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl,
    (spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl, ?_⟩
  decide

/-- `spongeDecodePos` recovers `(msg, j)` for `j ≤ k` and rejects out-of-range zero suffixes or
malformed unpadded block lists. -/
example :
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0]) =
      some ([true], ⟨1, by decide⟩) ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0, 0]) = none ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) ([] : List (BitString 4)) = none := by
  refine ⟨?_, ?_, ?_⟩
  · exact (spongeDecodePos_eq_some_iff (isSpongePadding_pad10star (r := 4) (by decide))
      (spongeUnpad10Star_eq_some_iff (r := 4) (by decide)) 1 _ [true] ⟨1, by decide⟩).mpr rfl
  · decide
  · decide

/-! ### External-module usability witness for single-stage indifferentiability composition -/

private noncomputable def saltedTargetGame {Salt HQuery HDigest : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq HDigest]
    (encode : Salt → HQuery) :
    SingleStageGame HQuery HDigest Empty Empty.elim HDigest where
  State := Salt
  init := ProbOracleComp.sample (ProbComp.uniform Salt)
  answer q := q.elim
  finalize guess s := do
    let y ← ProbOracleComp.query (encode s)
    pure (decide (guess = y))

private theorem succProbability_saltedTargetGame_ideal_le
    {Salt HQuery HDigest : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq HQuery] [Fintype HDigest] [Nonempty HDigest] [DecidableEq HDigest]
    (encode : Salt → HQuery) (hinj : Function.Injective encode)
    (A' : SingleStageAdversary Empty.elim HQuery HDigest HDigest) (qF : ℕ)
    (hA' : IsCostBounded (Sum.elim (fun _ => 0) singleStageCountAux) A'.run qF) :
    Pr[singleStageIdealGame (saltedTargetGame encode) (indiffLazyUniformRO HQuery HDigest) A'] ≤
      (qF : ℝ) / Fintype.card Salt + 1 / Fintype.card HDigest := by
  let ans := RandomOracle.answer (fun (_ : HQuery) => PMF.uniformOfFintype HDigest)
  let A0 : ProbOracleComp (fun _ : HQuery => HDigest) HDigest := OracleComp.interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (sumHandler (fun q : Empty => q.elim) ProbOracleComp.query)) A'.run
  have hA0 : ProbOracleComp.IsQueryBounded A0 qF := hA'.interpret fun q => by
    rcases q with n | (e | x)
    · exact ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin n)
    · exact e.elim
    · exact ProbOracleComp.isCostBounded_query (fun _ => 1) x
  have henn :
      singleStageIdealGame (saltedTargetGame encode) (indiffLazyUniformRO HQuery HDigest) A' true ≤
        (qF : ℝ≥0∞) * (Fintype.card Salt : ℝ≥0∞)⁻¹ + (Fintype.card HDigest : ℝ≥0∞)⁻¹ := by
    rw [singleStageIdealGame_eq_runWith]
    dsimp only [indiffLazyUniformRO]
    rw [PMF.pure_bind, show ProbOracleComp.runWith ans (saltedTargetGame (HDigest := HDigest)
        encode).init (fun _ => none) = PMF.map (α := Salt)
        (β := (saltedTargetGame (HDigest := HDigest) encode).State ×
          RandomOracle.Cache (fun _ : HQuery => HDigest))
        (fun s => (s, fun _ => none)) (PMF.uniformOfFintype Salt) by
          simp [saltedTargetGame, ProbComp.eval_uniform, PMF.map, Function.comp_def], PMF.bind_map]
    refine (Probability.PMF.bind_apply_le_add_const_on_support (PMF.uniformOfFintype Salt)
      (g := fun s => (ProbOracleComp.runWith (withTranscript ans) A0 (fun _ => none, [])).map
        fun (_, (_, tr)) => tr.any fun e => decide (e.1 = encode s))
      true fun s _ => by
        dsimp only [Function.comp_def]
        have hrun := (ProbOracleComp.runWith_map_state
          (fun q => ProbOracleComp.runWith ans
            (sumHandler (fun q : Empty => q.elim) ProbOracleComp.query q))
          (sumHandler (m := StateT ((saltedTargetGame (HDigest := HDigest) encode).State ×
              RandomOracle.Cache (fun _ : HQuery => HDigest)) PMF)
            (fun gq st => (ProbOracleComp.runWith ans (((saltedTargetGame encode).answer gq).run
              st.1) st.2).map fun ((r, g'), c') => (r, (g', c')))
            (fun aq st => (ans aq st.2).map fun (r, c') => (r, (st.1, c'))))
          (fun c => (s, c)) (fun q c => by
            rcases q with e | x
            · exact e.elim
            · simp only [OracleComp.sumHandler, ProbOracleComp.runWith_query])
          A'.run (fun _ => none)).symm
        rw [← ProbOracleComp.runWith_interpret_sumHandler] at hrun
        rw [hrun, PMF.bind_map]
        simpa only [saltedTargetGame, ans, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
          PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, id_eq] using
          RandomOracle.runWith_answer_predict_le (fun _ => PMF.uniformOfFintype HDigest) A0 id
            (fun _ => none) (encode s) _ (fun _ => by rw [PMF.uniformOfFintype_apply]) rfl).trans
      (add_le_add ?_ le_rfl)
    refine Probability.PMF.bind_uniformOfFintype_map_true_le
      (ProbOracleComp.runWith (withTranscript ans) A0 (fun _ => none, []))
      (fun s (_, (_, tr)) => tr.any fun e => decide (e.1 = encode s)) _ fun ⟨_, _, tr⟩ hm => ?_
    refine Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_filterMap tr
      (fun e => Finset.univ.toList.find? fun s => decide (encode s = e.1)) (fun _ => 1) _ qF
      (fun s hs => ?_) (fun _ _ _ _ => le_rfl) (by simpa using hA0.length_transcript_le _ hm)
    simp only [Set.mem_ofPred_eq, List.any_eq_true, decide_eq_true_eq] at hs
    obtain ⟨e, he, hEq⟩ := hs
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome (p := fun s => decide (encode s = e.1)).mpr
        ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), by simp [hEq]⟩)
    exact ⟨e, he, by rwa [hinj ((by simpa using List.find?_some hs' : encode s' = e.1).trans hEq)]
      at hs'⟩
  have hS : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD : (Fintype.card HDigest : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  simpa only [div_eq_mul_inv, one_div, one_mul] using henn

private def concreteSingleStageAdversary {PQuery PResp Out : Type}
    (q : PQuery) (out : PResp → Out) :
    SingleStageAdversary (GQuery := Empty) Empty.elim PQuery PResp Out where
  run := do
    let r ← singleStageQueryAux (GSpec := Empty.elim) q
    pure (out r)

private theorem concreteSingleStageAdversary_queryBounded {PQuery PResp Out : Type}
    (q : PQuery) (out : PResp → Out) :
    (concreteSingleStageAdversary q out).QueryBounded 0 1 where
  game_le := by
    let spec := SingleStageSpec (GQuery := Empty) Empty.elim PQuery PResp
    unfold concreteSingleStageAdversary singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountG (.inr q)).bind
      fun r => .pure (out r) 0).mono (by simp)
  aux_le := by
    let spec := SingleStageSpec (GQuery := Empty) Empty.elim PQuery PResp
    unfold concreteSingleStageAdversary singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountAux (.inr q)).bind
      fun r => .pure (out r) 0).mono (by simp)

/-- External-`module` usability and non-vacuity witness for single-stage composition with
prefix-free Merkle–Damgård (`singleStage_prefixFreeMD_stopBitEncode_succProbability_le`). -/
theorem witness_singleStage_prefixFreeMD_composition :
    let mdG := saltedTargetGame (HDigest := BitString 8)
      (fun s : BitString 7 => (⟨[s], by simp⟩ : {m : List (BitString 7) // m ≠ []}))
    Pr[singleStageRealGame mdG
        (prefixFreeMDConstruction (0 : BitString 8)
          (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (concreteSingleStageAdversary ((0 : BitString 8), (0 : BitString 8)) id)] ≤ 7 / 256 := by
  intro mdG
  have hmdG : mdG.QueryBounded 0 0 1 := ⟨ProbOracleComp.isCostBounded_sample _ _, fun q => q.elim,
    fun g s => ((ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind
      fun _ => .pure _ 0).mono (by simp)⟩
  have hmdL : mdG.HashQueriesSatisfy (fun m => m.val.length ≤ 1) :=
    ⟨ProbOracleComp.QueriesSatisfy.sample _, fun q => q.elim, fun g s =>
      (ProbOracleComp.QueriesSatisfy.query
        (p := fun m : {m : List (BitString 7) // m ≠ []} => m.val.length ≤ 1) le_rfl).bind
        fun _ => .pure _⟩
  have hmd := singleStage_prefixFreeMD_stopBitEncode_succProbability_le (0 : BitString 8) mdG
    0 0 1 1 0 1 ((1 : ℝ) / Fintype.card (BitString 7) + 1 / Fintype.card (BitString 8))
    hmdG hmdL
    (fun A' hA' => by
      simpa only [Nat.cast_one] using succProbability_saltedTargetGame_ideal_le
        (fun s : BitString 7 => (⟨[s], by simp⟩ : {m : List (BitString 7) // m ≠ []}))
        (fun _ _ h => by simpa using h) A' 1 hA'.aux_le)
    (concreteSingleStageAdversary ((0 : BitString 8), (0 : BitString 8)) id)
    (concreteSingleStageAdversary_queryBounded _ _)
  rw [card_bitString, card_bitString] at hmd
  norm_num at hmd
  exact hmd

/-- External-`module` usability and non-vacuity witness for single-stage composition with Sponge RF
(`singleStage_spongeRF_pad10star_succProbability_le`), Sponge RP
(`singleStage_spongeRP_pad10star_succProbability_le`), and two-game `ℝ≥0` advantage composition
(`singleStage_composition_advantage_le_nnreal`). -/
theorem witness_singleStage_sponge_composition :
    let spG := saltedTargetGame (HDigest := Fin 2 → BitString 4)
      (fun s : BitString 3 => List.ofFn s)
    let spG0 : SingleStageGame (List Bool) (Fin 2 → BitString 4) Empty Empty.elim
        (Fin 2 → BitString 4) :=
      { State := Unit, init := pure (), answer := fun q => q.elim,
        finalize := fun _ _ => pure false }
    Pr[singleStageRealGame spG (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (concreteSingleStageAdversary ((0 : BitString 4), (0 : BitString 8))
          fun r => fun _ => r.1)] ≤ 21 / 128 ∧
    Pr[singleStageRealGame spG (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        (concreteSingleStageAdversary (.forward ((0 : BitString 4), (0 : BitString 8)))
          fun r => fun _ => r.1)] ≤ 21 / 128 + 3 / 4096 ∧
    Game.advantage
      (singleStageRealGame spG (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (concreteSingleStageAdversary ((0 : BitString 4), (0 : BitString 8))
          fun r => fun _ => r.1))
      (singleStageRealGame spG0 (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (concreteSingleStageAdversary ((0 : BitString 4), (0 : BitString 8))
          fun r => fun _ => r.1)) ≤ (51 / 256 : ℝ≥0) := by
  intro spG spG0
  have hspG : spG.CostBounded (fun m => (spongePad10Star 4 m).length + 1) 0 0 2 :=
    ⟨ProbOracleComp.isCostBounded_sample _ _, fun q => q.elim, fun g s =>
      ((ProbOracleComp.isCostBounded_query (fun m => (spongePad10Star 4 m).length + 1)
        (List.ofFn s)).bind fun _ => .pure _ 0).mono (by
          have hlen : ∀ x : BitString 3, (spongePad10Star 4 (List.ofFn x)).length = 1 := by decide
          simp [hlen s])⟩
  have hspG0 : spG0.CostBounded (fun m => (spongePad10Star 4 m).length + 1) 0 0 0 :=
    ⟨.pure _ 0, fun q => q.elim, fun _ _ => .pure _ 0⟩
  let arf := concreteSingleStageAdversary ((0 : BitString 4), (0 : BitString 8))
    fun (r : BitString 4 × BitString 8) => fun (_ : Fin 2) => r.1
  let arp := concreteSingleStageAdversary
    (PermQuery.forward ((0 : BitString 4), (0 : BitString 8)))
    fun (r : BitString 4 × BitString 8) => fun (_ : Fin 2) => r.1
  have hspIdeal : ∀ A' : SingleStageAdversary Empty.elim (List Bool) (Fin 2 → BitString 4)
      (Fin 2 → BitString 4), A'.QueryBounded 0 1 →
      Pr[singleStageIdealGame spG (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4)) A'] ≤
        (1 : ℝ) / Fintype.card (BitString 3) + 1 / Fintype.card (Fin 2 → BitString 4) :=
    fun A' hA' => by
      simpa only [Nat.cast_one] using succProbability_saltedTargetGame_ideal_le
        (fun s : BitString 3 => List.ofFn s) List.ofFn_injective A' 1 hA'.aux_le
  have hrf := singleStage_spongeRF_pad10star_succProbability_le (r := 4) (c := 8) (by decide) 1 spG
    0 0 2 0 1 3 ((1 : ℝ) / Fintype.card (BitString 3) + 1 / Fintype.card (Fin 2 → BitString 4))
    hspG (by decide) hspIdeal arf (concreteSingleStageAdversary_queryBounded _ _)
  have hrp := singleStage_spongeRP_pad10star_succProbability_le (r := 4) (c := 8) (by decide) 1 spG
    0 0 2 0 1 3 ((1 : ℝ) / Fintype.card (BitString 3) + 1 / Fintype.card (Fin 2 → BitString 4))
    hspG (by decide) hspIdeal arp (concreteSingleStageAdversary_queryBounded _ _)
  have hind : ∀ D, D.CostBounded (spongeRFCost (spongePad10Star 4) 1) 3 →
      Game.advantage
        (indiffRealGame (spongeRFConstruction (spongePad10Star 4) 1)
          (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) D)
        (indiffIdealGame (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
          (simSpongeRF 1 (spongeUnpad10Star 4)) D) ≤ (9 / 256 : ℝ≥0) := fun D hD => by
    have h := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 3 hD
    rw [card_bitString, indiffAdvantage] at h
    norm_num at h
    exact NNReal.coe_le_coe.mp (by simpa using h)
  have hnn := singleStage_composition_advantage_le_nnreal spG spG0
    (spongeRFConstruction (spongePad10Star 4) 1)
    (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
    (simSpongeRF 1 (spongeUnpad10Star 4)) (spongeRFCost (spongePad10Star 4) 1)
    0 0 2 0 0 0 1 0 1 1 3 3 (33 / 256 : ℝ≥0) (9 / 256 : ℝ≥0) (9 / 256 : ℝ≥0)
    (simSpongeRF_queryBounded 1 (spongeUnpad10Star 4)) hspG hspG0 (fun _ => le_rfl) (by decide)
    (by decide) hind hind (fun A' hA' => by
      have h0 : singleStageIdealGame spG0 (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
          A' = PMF.pure false := by
        rw [singleStageIdealGame_eq_runWith]
        simp [spG0, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
      have h1 := hspIdeal A' hA'
      rw [card_bitString, Fintype.card_fun, Fintype.card_fin, card_bitString] at h1
      norm_num at h1
      refine NNReal.coe_le_coe.mp ?_
      rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, h0]
      have hnn0 : 0 ≤ Pr[singleStageIdealGame spG
          (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4)) A'] := ENNReal.toReal_nonneg
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, sub_zero,
        abs_of_nonneg hnn0]
      simpa using h1)
    arf (concreteSingleStageAdversary_queryBounded _ _)
  rw [card_bitString, Fintype.card_fun, Fintype.card_fin, card_bitString, card_bitString] at hrf hrp
  norm_num at hrf hrp
  exact ⟨hrf, by linarith, hnn.trans (by norm_num)⟩

end CslibFrontierTests.Crypto.HashIndifferentiability
