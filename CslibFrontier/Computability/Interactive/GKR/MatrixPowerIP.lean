/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Interactive.GKR.MatrixPower
public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Interactive.GKR.WordRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# A word verifier for repeated squaring

This file runs the repeated-squaring protocol `MatrixPower.protocol` as a native word-level
verifier over the prime field `ZMod p`, for a family of `2 ^ m × 2 ^ m` natural-number matrices
`M ι` (`MatrixPower.Family`). An instance `(ι, u₀, v₀)` (`MatrixPower.Instance`) asks whether the
entry `(u₀, v₀)` of `M ι ^ 2 ^ t` equals `1`, where `t` is the number of squarings of the family.

The verifier (`MatrixPower.wordVerifier`) selects the prime
`p = bertrandPrime (16 * m * t + 4)`, draws every field challenge with fair coins, and at each of
the `t` levels runs `m` native sumcheck rounds (`sumcheckStep`) followed by a line test
(`MatrixPower.lineExec`). Its only access to the matrix is one call to the family's evaluator of
the multilinear extension of `M ι` modulo `p` at the final point.

* **Exact simulation.** For the selected prime `p`, the word verifier is the word-level
  compilation of the interactive verifier of `MatrixPower.protocol` with fair-coin challenge
  samplers.
* **Soundness.** Against every stateful word prover `Cslib.Complexity.Prover Unit`, a claim that
  fails modulo `p` is accepted with probability at most `(4 * m * t + 1) / p`: `4 * m * t / p`
  from the algebraic protocol and `1 / p` from fair-coin sampling
  (`MatrixPower.acceptProb_wordVerifier_le`). For matrices whose rows sum to at most `1`, such as
  deterministic transition matrices, this gives soundness `1 / 4` for the entry claim
  (`MatrixPower.acceptProb_wordVerifier_le_quarter`).
* **Completeness.** A computationally unbounded honest prover is accepted with probability `1` on
  every true claim (`MatrixPower.exists_acceptProb_wordVerifier_eq_one`).
* **Verifier clock.** When the number of address bits and the number of squarings are computable
  in unary and the evaluator is polynomial-time, the verifier is strict oracle-polynomial-time
  (`MatrixPower.isOraclePPTOn_wordVerifier`). Together with soundness and completeness this gives
  an interactive proof (`MatrixPower.isInteractiveProof_wordVerifier`) and `IP` membership
  (`MatrixPower.mem_IP`) for entry claims of powers of matrices with row sums at most `1`.

A time-bounded honest prover is not addressed here; the honest prover above is the compiled
interactive prover of `MatrixPower.protocol`.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.Family`, `Cslib.Interactive.GKR.MatrixPower.Instance`,
  `Cslib.Interactive.GKR.MatrixPower.Instance.Holds`: matrix families with a modular evaluator of
  their multilinear extensions, entry instances, and the entry claim.
* `Cslib.Interactive.GKR.MatrixPower.Family.IsPolyTime`: efficiency of a family.
* `Cslib.Interactive.GKR.MatrixPower.modulus`, `Cslib.Interactive.GKR.MatrixPower.wordVerifier`:
  the selected prime and the word verifier.
* `Cslib.Interactive.GKR.MatrixPower.historyChallenges`,
  `Cslib.Interactive.GKR.MatrixPower.nextPoint`, `Cslib.Interactive.GKR.MatrixPower.levelPoint`:
  history decoding and verifier point tracking for history-based provers.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_le`,
  `Cslib.Interactive.GKR.MatrixPower.Instance.pow_entry_eq_zero_of_not_holds`,
  `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_le_quarter`: soundness.
* `Cslib.Interactive.GKR.MatrixPower.exists_acceptProb_wordVerifier_eq_one`,
  `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_of_honestHistory`: perfect
  completeness (unbounded and for any honest history-based prover).
* `Cslib.Interactive.GKR.MatrixPower.queryBounds_wordVerifier`: prover-independent round-count
  (`2 * F.steps a.index * (F.dim a.index + 1)`) and verifier query-length
  (`(encNat (modulus F a.index)).length`) budgets against every stateful prover.
* `Cslib.Interactive.GKR.MatrixPower.support_run_wordVerifier_ofHistoryFun_bounds`,
  `Cslib.Interactive.GKR.MatrixPower.twoWayComm_wordVerifier_ofHistoryFun_le`: transcript,
  per-message, and total two-way communication bounds against any bounded history-based prover.
* `Cslib.Interactive.GKR.MatrixPower.isOraclePPTOn_wordVerifier`: the verifier clock.
* `Cslib.Interactive.GKR.MatrixPower.isInteractiveProof_wordVerifier`,
  `Cslib.Interactive.GKR.MatrixPower.mem_IP`: interactive proof and `IP` membership.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
-/

public section

namespace Cslib.Interactive.GKR.MatrixPower

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState encWordState)
open Polynomial (evalCoeffListMod)
open scoped ENNReal

/-! ### Families, instances and the word verifier -/

/-- A family of `2 ^ m × 2 ^ m` natural-number matrices indexed by `I`, with a number of squarings
and an evaluator of the multilinear extension of each matrix modulo a prime. -/
structure Family (I : Type) where
  /-- The number `m` of address bits of rows and columns. -/
  dim : I → ℕ
  /-- The number `t` of squarings: claims are about entries of `matrix ι ^ 2 ^ t`. -/
  steps : I → ℕ
  /-- The base matrix. -/
  matrix : (ι : I) → Matrix (Fin (dim ι) → Bool) (Fin (dim ι) → Bool) ℕ
  /-- The value of the multilinear extension modulo `p` at the point given by `dim + dim`
  residues. -/
  evalBase : I → ℕ → List ℕ → ℕ
  /-- The evaluator is correct modulo every prime. -/
  evalBase_spec : ∀ ι p, p.Prime → ∀ pt : List ℕ,
    ((evalBase ι p pt : ℕ) : ZMod p) = eval (vecOfList p (dim ι + dim ι) pt)
      (multilinearExtension (table ((matrix ι).map (Nat.cast : ℕ → ZMod p))))

/-- An entry claim: a family index and the row and column addresses as bit words. -/
structure Instance (I : Type) where
  /-- The family index. -/
  index : I
  /-- The row address. -/
  row : List Bool
  /-- The column address. -/
  col : List Bool

/-- Framed encoding of an entry claim. -/
enc_structure encInstance (I : Type) (encI : I ↪ List Bool) : Instance I where
  index : encI,
  row : encBits,
  col : encBits

/-- Efficiency of a family under an index encoding: the numbers of address bits and of squarings
are polynomial-time computable in unary, and the evaluator of the multilinear extension is
polynomial-time on the index, the binary modulus and the point. -/
structure Family.IsPolyTime {I : Type} (F : Family I) (encI : I ↪ List Bool) : Prop where
  /-- The number of address bits is polynomial-time computable in unary. -/
  dim : ComputableInPolyTime F.dim encI encUnary
  /-- The number of squarings is polynomial-time computable in unary. -/
  steps : ComputableInPolyTime F.steps encI encUnary
  /-- The evaluator is polynomial-time. -/
  evalBase : ComputableInPolyTime (fun q : I × ℕ × List ℕ => F.evalBase q.1 q.2.1 q.2.2)
    (encProd encI (encProd encNat encNatList)) encNat

variable {I : Type}

/-- The claim of `a`: the row and column words have length `dim`, and the entry of
`matrix ^ 2 ^ steps` at these addresses is `1`. -/
@[expose] def Instance.Holds (F : Family I) (a : Instance I) : Prop :=
  a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index ∧
    (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) = 1

/-- The prime field size `bertrandPrime (16 * m * t + 4)`, larger than `16 * m * t + 4`. -/
@[expose] def modulus (F : Family I) (ι : I) : ℕ :=
  bertrandPrime (16 * F.dim ι * F.steps ι + 4)

/-- The selected modulus is a prime larger than `16 * m * t + 4`. -/
theorem modulus_spec (F : Family I) (ι : I) :
    (modulus F ι).Prime ∧ 16 * F.dim ι * F.steps ι + 4 < modulus F ι :=
  ⟨(bertrandPrime_spec (by omega)).1, (bertrandPrime_spec (by omega)).2.1⟩

/-- The verifier's state between levels: the claimed point as residues, the claimed value and the
accumulated check bit. -/
private structure PointState where
  /-- The claimed point, as `m + m` residues. -/
  point : List ℕ
  /-- The claimed value of the multilinear extension at `point`. -/
  value : ℕ
  /-- Whether every check so far has passed. -/
  ok : Bool

/-- Framed encoding of a verifier state. -/
private enc_structure encPointState : PointState where
  point : encNatList,
  value : encNat,
  ok : encBool

/-- The line test of one level after the sumcheck rounds ended in `sc`: read the restriction `q`
of the multilinear extension to the line from `(u, z*)` to `(z*, v)`, send a field challenge `t`
drawn with `cw` fair coins, check `q 0 * q 1` against the last sumcheck claim, and keep the claim
at `ℓ(t)`. -/
private noncomputable def lineExec (p cw m : ℕ) (st : PointState) (sc : WordState) :
    FunctionOracleComp Unit PointState := do
  let raw ← List.take (polyLimit p (m + m)) <$> ProbOracleComp.query ((), [])
  let t ← ProbOracleComp.sample (sampleModNat cw p)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat t)
  let rs := decodeResidues p (m + m) raw
  pure ⟨lineMod p (m + m) (st.point.take m ++ sc.challenges)
      (sc.challenges ++ (st.point.drop m).take m) t,
    evalCoeffListMod p t rs,
    sc.ok && decide (evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p)⟩

/-- One level: `m` native sumcheck rounds from the claimed value, then the line test. -/
private noncomputable def levelExec (p cw m : ℕ) (st : PointState) :
    FunctionOracleComp Unit PointState :=
  OracleComp.iterate m (sumcheckStep p cw) ⟨[], st.value, st.ok⟩ >>= lineExec p cw m st

/-- The number of field challenges, `m + 1` per level. -/
private def challengeCount (F : Family I) (ι : I) : ℕ := F.steps ι * (F.dim ι + 1)

/-- The initial verifier state: the Boolean point `(u₀, v₀)` with claimed value `1`. -/
private def startState (a : Instance I) : PointState :=
  ⟨(a.row ++ a.col).map Bool.toNat, 1, true⟩

/-- **The word verifier** for the entry claim of `a`: check the address lengths, run the `t`
levels over `ZMod (modulus F a.index)` and finish with one evaluation of the base matrix. -/
noncomputable def wordVerifier (F : Family I) (a : Instance I) : FunctionOracleComp Unit Bool :=
  let p := modulus F a.index
  if decide (a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index) then
    (fun final : PointState =>
      final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)) <$>
      OracleComp.iterate (F.steps a.index)
        (levelExec p (coinBits p (challengeCount F a.index)) (F.dim a.index)) (startState a)
  else pure false

private theorem levelExec_bounds {p cw m : ℕ} (hp : 0 < p) (st next : PointState)
    (h : next ∈ OracleComp.support (levelExec p cw m st)) :
    next.point.length = m + m ∧ (∀ v ∈ next.point, (encNat v).length ≤ (encNat p).length) ∧
      (encNat next.value).length ≤ (encNat p).length + 1 := by
  simp only [levelExec, lineExec, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure,
    OracleComp.supportWith_query, ProbOracleComp.query, Set.mem_singleton_iff, Set.mem_univ,
    true_and] at h
  rcases h with ⟨sc, -, _, ⟨_, rfl⟩, t, -, _, ⟨_, rfl⟩, rfl⟩
  refine ⟨length_lineMod .., fun v hv => ?_, evalCoeffListMod_size_le⟩
  simpa only [encNat_apply, Nat.size_eq_bits_len] using
    Nat.size_le_size (mem_lineMod_lt hp _ _ _ v hv).le

/-- **Prover-independent round-count and verifier-query-length budgets** for `wordVerifier F a`:
against every stateful `Complexity.Prover Unit`, the verifier makes at most
`2 * F.steps a.index * (F.dim a.index + 1)` external queries, each of bit-length at most
`(encNat (modulus F a.index)).length`. -/
theorem queryBounds_wordVerifier (F : Family I) (a : Instance I) :
    (wordVerifier F a).IsQueryBounded (2 * F.steps a.index * (F.dim a.index + 1)) ∧
      (wordVerifier F a).QueriesSatisfy fun req =>
        req.2.length ≤ (encNat (modulus F a.index)).length := by
  set p := modulus F a.index
  have hp : 0 < p := (modulus_spec F a.index).1.pos
  have hlev (cw : ℕ) (st : PointState) :
      (levelExec p cw (F.dim a.index) st).IsQueryBounded (2 * (F.dim a.index + 1)) ∧
        (levelExec p cw (F.dim a.index) st).QueriesSatisfy fun req =>
          req.2.length ≤ (encNat p).length := by
    have hsc := fun sc => sumcheckStep_queryBounds (cw := cw) hp le_rfl sc
    have hline (sc : WordState) :
        (lineExec p cw (F.dim a.index) st sc).IsQueryBounded 2 ∧
          (lineExec p cw (F.dim a.index) st sc).QueriesSatisfy fun req =>
            req.2.length ≤ (encNat p).length :=
      polyChallengeRound_queryBounds hp le_rfl (fun _ _ => .pure _ 0) fun _ _ _ => .pure _
    refine ⟨((OracleComp.IsCostBounded.iterate (fun sc => (hsc sc).1) (F.dim a.index)
        ⟨[], st.value, st.ok⟩).bind fun sc => (hline sc).1).mono (le_of_eq (by ring)),
      ((OracleComp.IsCostBounded.iterate (fun sc => (hsc sc).2) (F.dim a.index)
        ⟨[], st.value, st.ok⟩).mono (by simp)).bind fun sc => (hline sc).2⟩
  unfold wordVerifier
  dsimp only
  split_ifs
  · refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.iterate (fun st => (hlev _ st).1)
          (F.steps a.index) (startState a)).mono (le_of_eq (by ring))),
      (OracleComp.queriesSatisfy_map_iff _ _).mpr
        ((OracleComp.IsCostBounded.iterate (fun st => (hlev _ st).2)
          (F.steps a.index) (startState a)).mono (by simp))⟩
  · exact ⟨.pure false _, OracleComp.QueriesSatisfy.pure false⟩

/-! ### Exact simulation -/

section Simulation

variable {p : ℕ} [Fact p.Prime]

/-- Word codecs of one level. -/
private noncomputable def stepCodecs (p : ℕ) [Fact p.Prime] (m : ℕ) :
    RoundCodecs (stepSpec (ZMod p) m) :=
  roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m) (sumcheckCodecs p m)
    (polyProverCodec p (m + m), fieldChallengeCodec p, ())

/-- Fair-coin challenge samplers of one level. -/
private noncomputable def stepSamplers (p cw : ℕ) [Fact p.Prime] (m : ℕ) :
    PerChallenge ProbComp (stepSpec (ZMod p) m) :=
  PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
    (Sumcheck.roundSpec (ZMod p)) (sumcheckSamplersApprox p cw m)
    (Nat.cast <$> sampleModNat cw p, ())

/-- Word codecs of `t` levels. -/
private noncomputable def protocolCodecs (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (t : ℕ) → RoundCodecs (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => roundCodecsAppend (stepSpec (ZMod p) m) (stepCodecs p m) (protocolCodecs p m t)

/-- Fair-coin challenge samplers of `t` levels. -/
private noncomputable def protocolSamplers (p cw : ℕ) [Fact p.Prime] (m : ℕ) :
    (t : ℕ) → PerChallenge ProbComp (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
      (stepSamplers p cw m) (protocolSamplers p cw m t)

/-- The claim carried by a verifier state that has passed all checks. -/
private def PointState.toClaim? (p m : ℕ) (st : PointState) : Option (LevelClaim (ZMod p) m) :=
  if st.ok then some (.ofPoint (vecOfList p (m + m) st.point) (st.value : ZMod p)) else none

private theorem runWith_lineExec_eq {m : ℕ} (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) (st : PointState) (hpt : st.point.length = m + m) (sc : WordState)
    (hsc : sc.challenges.length = m) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (lineExec p cw m st sc) s).map
        (Prod.map (PointState.toClaim? p m) id) =
      ProbOracleComp.runWith respond
        (runWordState (lineStep N).verifier
          (polyProverCodec p (m + m), fieldChallengeCodec p, ())
          (Nat.cast <$> sampleModNat cw p, ())
          ((toSumcheckClaim? p m sc).map fun c =>
            (⟨vecOfList p (m + m) st.point, c⟩ : LevelEnd (ZMod p) m))) s := by
  simp only [lineExec, runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_pure, Function.comp_def,
    Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [val_natCast_of_mem_sampleModNat (Nat.Prime.pos Fact.out) ht]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  by_cases hok : sc.ok
  · simp only [hok, ↓reduceIte, Option.map_some, Option.bind_some]
    rw [lineStep_outputOn]
    set word := raw.take (polyLimit p (m + m)) with hword
    set rs := decodeResidues p (m + m) word with hrs
    set q : Polynomial (ZMod p) := decodePoly p (m + m) word with hq
    set xEnd : LevelEnd (ZMod p) m :=
      ⟨vecOfList p (m + m) st.point, ⟨vecOfList p m sc.challenges, (sc.claim : ZMod p)⟩⟩ with hx
    have hl : xEnd.left = vecOfList p (m + m) (st.point.take m ++ sc.challenges) := by
      rw [vecOfList_append (by simp [hpt]), vecOfList_take_castAdd]
    have hr : xEnd.right = vecOfList p (m + m) (sc.challenges ++ (st.point.drop m).take m) := by
      rw [vecOfList_append hsc, vecOfList_drop_natAdd]
    have hq0 : q.eval 0 = ((evalCoeffListMod p 0 rs : ℕ) : ZMod p) := by
      simpa using eval_decodePoly (p := p) (m + m) word 0
    have hq1 : q.eval 1 = ((evalCoeffListMod p 1 rs : ℕ) : ZMod p) := by
      simpa using eval_decodePoly (p := p) (m + m) word 1
    have hacc : lineAccepts xEnd q ↔
        evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p := by
      rw [lineAccepts, and_iff_right (natDegree_decodePoly_le (m + m) word), hq0, hq1,
        ← Nat.cast_mul, ← ZMod.natCast_eq_natCast_iff', eq_comm]
    let E := evalCoeffListMod p 0 (decodeResidues p (m + m) (raw.take (polyLimit p (m + m)))) *
      evalCoeffListMod p 1 (decodeResidues p (m + m) (raw.take (polyLimit p (m + m)))) % p
    by_cases hline : evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p
    · have hE : E = sc.claim % p := hline
      rw [ite_eq_left (hacc.mpr hline)]
      simp only [PointState.toClaim?, Bool.true_and, lineClaim]
      rw [ite_eq_left (decide_eq_true hE), vecOfList_lineMod, ← hl, ← hr,
        ← eval_decodePoly (m + m) _ t]
    · have hE : ¬ E = sc.claim % p := hline
      rw [ite_eq_right (fun h => hline (hacc.mp h))]
      simp only [PointState.toClaim?, Bool.true_and]
      rw [ite_eq_right (by simpa only [decide_eq_true_eq] using hE)]
  · simp [hok, PointState.toClaim?]

private theorem runWith_levelExec_eq {m : ℕ} (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) (st : PointState) (hpt : st.point.length = m + m) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (levelExec p cw m st) s).map
        (Prod.map (PointState.toClaim? p m) id) =
      ProbOracleComp.runWith respond
        (runWordState (step N).verifier (stepCodecs p m) (stepSamplers p cw m)
          (PointState.toClaim? p m st)) s := by
  let z := vecOfList p (m + m) st.point
  let sc₀ : WordState := ⟨[], st.value, st.ok⟩
  have hStepV : (step N).verifier = (sumcheckStage N).verifier.append (lineStep N).verifier := rfl
  rw [hStepV, stepCodecs, stepSamplers, runWordState_append]
  have hStart : PointState.toClaim? p m st = (toSumcheckClaim? p 0 sc₀).map (Sigma.mk z) := by
    have hel : Fin.elim0 = vecOfList p 0 [] := funext fun j => j.elim0
    by_cases hok : st.ok <;> simp [PointState.toClaim?, toSumcheckClaim?, sc₀, hok, z, hel]
  have hStage := runWith_sumcheckStage_eq (coinWidth := cw) (summandAt N) z sc₀ rfl m respond s
  rw [← hStart] at hStage
  unfold levelExec
  simpa only [Prod.map_id, PMF.map_id] using
    runWith_map_bind_eq respond
      (OracleComp.iterate m (sumcheckStep p cw) sc₀)
      (runWordState (sumcheckStage N).verifier (sumcheckCodecs p m)
        (sumcheckSamplersApprox p cw m) (PointState.toClaim? p m st))
      (fun sc => (toSumcheckClaim? p m sc).map (Sigma.mk z))
      (lineExec p cw m st)
      (runWordState (lineStep N).verifier (polyProverCodec p (m + m), fieldChallengeCodec p, ())
        (Nat.cast <$> sampleModNat cw p, ()))
      (PointState.toClaim? p m) id s hStage
      fun sc hsc s' => by
        simpa only [PMF.map_id, Prod.map_id] using
          runWith_lineExec_eq N cw st hpt sc
            (length_challenges_of_mem_iterate_sumcheckStep sc₀ rfl sc hsc) respond s'

/-- The verdict of the input step for `M` on a final verifier state. -/
private noncomputable def PointState.verdict? {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (st : PointState) : Option Unit :=
  (st.toClaim? p m).bind fun y => (inputStep M).verifier.outputOn y ()

private theorem runWith_protocol_eq {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) :
    ∀ (t : ℕ) (st : PointState), st.point.length = m + m →
      ∀ {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate t (levelExec p cw m) st) s).map
          (Prod.map (PointState.verdict? M) id) =
        ProbOracleComp.runWith respond
          (runWordState (protocol M t).verifier (protocolCodecs p m t)
            (protocolSamplers p cw m t) (PointState.toClaim? p m st)) s
  | 0, st, _, State, respond, s => by
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, protocol, protocolSpec, protocolCodecs, protocolSamplers, runWordState,
        runWordRounds, ProbOracleComp.runWith_map, PointState.verdict?, ↓reduceIte]
  | t + 1, st, hpt, State, respond, s => by
      rw [OracleComp.iterate_succ_bind]
      have hV : (protocol M (t + 1)).verifier =
          (step (M ^ 2 ^ t)).verifier.append (protocol M t).verifier := rfl
      rw [hV]
      change _ = ProbOracleComp.runWith respond
        (runWordState ((step (M ^ 2 ^ t)).verifier.append (protocol M t).verifier)
          (roundCodecsAppend (stepSpec (ZMod p) m) (stepCodecs p m) (protocolCodecs p m t))
          (PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
            (stepSamplers p cw m) (protocolSamplers p cw m t))
          (PointState.toClaim? p m st)) s
      rw [runWordState_append]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond (levelExec p cw m st)
          (runWordState (step (M ^ 2 ^ t)).verifier (stepCodecs p m) (stepSamplers p cw m)
            (PointState.toClaim? p m st))
          (PointState.toClaim? p m) (OracleComp.iterate t (levelExec p cw m))
          (runWordState (protocol M t).verifier (protocolCodecs p m t)
            (protocolSamplers p cw m t))
          (PointState.verdict? M) id s (runWith_levelExec_eq (M ^ 2 ^ t) cw st hpt respond s)
          fun next hnext s' => by
            simpa only [Prod.map_id, PMF.map_id] using
              runWith_protocol_eq M cw t next
                (levelExec_bounds (Nat.Prime.pos Fact.out) st next hnext).1 respond s'

/-- Per-round sampler errors of `t` levels: `ε` for each of the `m + 1` challenges of a level. -/
private noncomputable def protocolCloseErrors (p : ℕ) [Fact p.Prime] (ε : ℝ≥0∞) (m : ℕ) :
    (t : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
      (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
        (Sumcheck.roundSpec (ZMod p))
        (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p)) (fun _ => (ε, ())) m)
        (ε, ()))
      (protocolCloseErrors p ε m t)

private theorem sum_protocolCloseErrors (ε : ℝ≥0∞) (m : ℕ) :
    ∀ t, PerChallenge.sum (protocolSpec (ZMod p) m t) (protocolCloseErrors p ε m t) =
      ((t * (m + 1) : ℕ) : ℝ≥0∞) * ε
  | 0 => by simp [protocolCloseErrors, protocolSpec, PerChallenge.sum]
  | t + 1 => by
      change PerChallenge.sum (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _
          (PerChallenge.append _ _
            (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p)) _ m) (ε, ()))
          (protocolCloseErrors p ε m t)) = _
      rw [PerChallenge.sum_append, PerChallenge.sum_append, PerChallenge.sum_iterate,
        sum_protocolCloseErrors ε m t]
      simp [PerChallenge.sum]
      ring

private theorem closeTo_protocolSamplers {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (cw : ℕ) :
    ∀ t, PerChallenge.CloseTo (protocolSpec (ZMod p) m t) (protocol M t).verifier.samplers
      (protocolSamplers p cw m t) (protocolCloseErrors p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m t)
  | 0 => trivial
  | t + 1 => by
      change PerChallenge.CloseTo (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
            (Sumcheck.roundSpec (ZMod p)) (Sumcheck.samplers (ZMod p) m)
            (ProbComp.uniform (ZMod p), ()))
          (protocol M t).verifier.samplers)
        (PerChallenge.append _ _ (stepSamplers p cw m) (protocolSamplers p cw m t))
        (protocolCloseErrors p _ m (t + 1))
      exact closeTo_perChallenge_append
        (closeTo_perChallenge_append (closeTo_sumcheckSamplers m)
          ⟨closeTo_uniform_sampleModNat p cw, trivial⟩)
        (closeTo_protocolSamplers M cw t)

private theorem suppSub_protocolSamplers {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (cw : ℕ) :
    ∀ t, PerChallenge.SuppSub (protocolSpec (ZMod p) m t) (protocolSamplers p cw m t)
      (protocol M t).verifier.samplers
  | 0 => trivial
  | t + 1 => by
      change PerChallenge.SuppSub (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _ (stepSamplers p cw m) (protocolSamplers p cw m t))
        (PerChallenge.append _ _
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
            (Sumcheck.roundSpec (ZMod p)) (Sumcheck.samplers (ZMod p) m)
            (ProbComp.uniform (ZMod p), ()))
          (protocol M t).verifier.samplers)
      exact suppSub_perChallenge_append
        (suppSub_perChallenge_append (suppSub_sumcheckSamplers m)
          ⟨fun y _ => by
            rw [ProbComp.eval_uniform, PMF.mem_support_iff, PMF.uniformOfFintype_apply]
            exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _),
            trivial⟩)
        (suppSub_protocolSamplers M cw t)

private theorem challengesLawful_protocolCodecs (m : ℕ) :
    ∀ t, RoundCodecs.ChallengesLawful (protocolCodecs p m t)
  | 0 => trivial
  | t + 1 => challengeCodecsLawful_append
      (challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p m)
        ⟨fieldChallengeCodec_lawful, trivial⟩)
      (challengesLawful_protocolCodecs m t)

private theorem validStrat_protocol {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) :
    ∀ t (claim : LevelClaim (ZMod p) m),
      ∀ st ∈ OracleComp.support ((protocol M t).prover claim ()),
        ProverStrategy.ValidForCodecs (fun _ => True) (protocolSpec (ZMod p) m t)
          (protocolCodecs p m t) st
  | 0, _, _, _ => trivial
  | t + 1, claim, st, hst => by
      obtain ⟨st₁, hst₁, hst'⟩ := (OracleComp.mem_supportWith_bind_iff
        (possible := fun _ => Set.univ) (program := (step (M ^ 2 ^ t)).prover claim ())
        (next := fun st₁ => ProverStrategy.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
          st₁ fun ⟨nextClaim, _⟩ => (protocol M t).prover nextClaim ())
        (b := st)).mp hst
      refine validStrat_append (Q := fun _ : LevelClaim (ZMod p) m × Unit => True) _
        (stepCodecs p m) (protocolCodecs p m t) st₁ _ ?_
        (fun ⟨nextClaim, _⟩ _ st₂ hst₂ => validStrat_protocol M t nextClaim st₂ hst₂) st hst'
      obtain ⟨st₀, hst₀, hst₁'⟩ := (OracleComp.mem_supportWith_bind_iff
        (possible := fun _ => Set.univ) (program := (sumcheckStage (M ^ 2 ^ t)).prover claim ())
        (next := fun st₀ => ProverStrategy.append
          (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m) (Sumcheck.roundSpec (ZMod p)) st₀
          fun ⟨endClaim, _⟩ => (lineStep (M ^ 2 ^ t)).prover endClaim ())
        (b := st₁)).mp hst₁
      refine validStrat_append (Q := fun _ : LevelEnd (ZMod p) m × Unit => True) _
        (sumcheckCodecs p m) (polyProverCodec p (m + m), fieldChallengeCodec p, ()) st₀ _
        (validStrat_bundleRounds (summandAt (M ^ 2 ^ t)) (fun _ => degreeOf_summand_le _ _ _)
          le_rfl claim st₀ hst₀) ?_ st₁ hst₁'
      intro ⟨endClaim, _⟩ _ st₂ hst₂
      simp only [lineStep, OracleComp.support, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hst₂
      subst hst₂
      intro q st₃ hq
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      refine ⟨?_, fun _ _ _ => trivial⟩
      simp only [polyProverCodec, ProverCodec.ofTotal]
      congr 1
      exact decodePoly_take_encodePoly (natDegree_restrictLine_le _ _ _)

private theorem inputStep_outputOn {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (y : LevelClaim (ZMod p) m) :
    (inputStep M).verifier.outputOn y () =
      if eval y.point (multilinearExtension (table M)) = y.value then some () else none :=
  rfl

end Simulation

/-! ### Soundness and completeness -/

/-- The base matrix of the family index `ι` over `ZMod p`. -/
abbrev baseMod (F : Family I) (ι : I) (p : ℕ) :
    Matrix (Fin (F.dim ι) → Bool) (Fin (F.dim ι) → Bool) (ZMod p) :=
  (F.matrix ι).map (Nat.cast : ℕ → ZMod p)

/-- Casting entries of `(F.matrix ι) ^ k` to `ZMod p` agrees with `baseMod F ι p ^ k`. -/
theorem baseMod_pow_apply (F : Family I) (ι : I) (p k : ℕ)
    (u v : Fin (F.dim ι) → Bool) :
    (baseMod F ι p ^ k) u v = ((F.matrix ι ^ k) u v : ZMod p) := by
  have h : baseMod F ι p = (Nat.castRingHom (ZMod p)).mapMatrix (F.matrix ι) := rfl
  rw [h, ← map_pow]
  rfl

/-- Converting a length-`k` Boolean list via `Bool.toNat` yields `bitPoint (ofList k u)`. -/
theorem vecOfList_map_toNat {k : ℕ} (p : ℕ) {u : List Bool} (hu : u.length = k) :
    vecOfList p k (u.map Bool.toNat) = bitPoint (R := ZMod p) (ofList k u) := by
  funext j
  simp only [vecOfList, ofList, bitPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show (j : ℕ) < u.length by omega), Option.map_some,
    Option.getD_some]
  cases u[(j : ℕ)] <;> simp [bitVal]

/-- Decoding `(a.row ++ a.col).map Bool.toNat` gives the `bitPoint` of the appended endpoints. -/
theorem vecOfList_startState (p : ℕ) (a : Instance I) {k : ℕ} (hrow : a.row.length = k)
    (hcol : a.col.length = k) :
    vecOfList p (k + k) ((a.row ++ a.col).map Bool.toNat) =
      bitPoint (R := ZMod p) (Fin.append (ofList k a.row) (ofList k a.col)) := by
  rw [← ofList_append hrow hcol]
  exact vecOfList_map_toNat p (by simp [hrow, hcol])

private theorem pointState_verdict_isSome {p : ℕ} [hp : Fact p.Prime] (F : Family I) (ι : I)
    (final : PointState) :
    (final.ok && decide (F.evalBase ι p final.point % p = final.value % p)) =
      (PointState.verdict? (baseMod F ι p) final).isSome := by
  have hiff : F.evalBase ι p final.point % p = final.value % p ↔
      eval (vecOfList p (F.dim ι + F.dim ι) final.point)
        (multilinearExtension (table (baseMod F ι p))) = (final.value : ZMod p) := by
    rw [← ZMod.natCast_eq_natCast_iff', F.evalBase_spec ι p hp.out final.point]
  cases hok : final.ok
  · simp only [PointState.verdict?, PointState.toClaim?, hok, Bool.false_eq_true, ↓reduceIte,
      Option.bind_none, Option.isSome_none, Bool.false_and]
  · simp only [PointState.verdict?, PointState.toClaim?, hok, ↓reduceIte, Option.bind_some,
      inputStep_outputOn, Bool.true_and]
    split_ifs with h
    · exact decide_eq_true (hiff.mpr h)
    · exact decide_eq_false (fun h' => h (hiff.mp h'))

private theorem runWith_wordVerifier (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime]
    (hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith respond (wordVerifier F a) s =
      ProbOracleComp.runWith respond
        (Verifier.wordVerifierWith
          (protocol (baseMod F a.index (modulus F a.index)) (F.steps a.index)).verifier
          (protocolCodecs (modulus F a.index) (F.dim a.index) (F.steps a.index))
          (protocolSamplers (modulus F a.index)
            (coinBits (modulus F a.index) (challengeCount F a.index)) (F.dim a.index)
            (F.steps a.index))
          (ofEntry (ofList _ a.row) (ofList _ a.col) 1)) s := by
  rw [wordVerifierWith_eq_runWordState]
  simp only [wordVerifier, hlen.1, hlen.2, and_self, decide_true, ↓reduceIte]
  have hstart : (startState a).point.length = F.dim a.index + F.dim a.index := by
    simp only [startState, List.length_map, List.length_append, hlen.1, hlen.2]
  have hx0 : PointState.toClaim? (modulus F a.index) (F.dim a.index) (startState a) =
      some (ofEntry (ofList (F.dim a.index) a.row) (ofList (F.dim a.index) a.col) 1) := by
    simp only [PointState.toClaim?, startState, ↓reduceIte, Nat.cast_one]
    rw [vecOfList_startState (modulus F a.index) a hlen.1 hlen.2]
  rw [← hx0, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ← runWith_protocol_eq (baseMod F a.index (modulus F a.index)) _ (F.steps a.index)
      (startState a) hstart respond s, PMF.map_comp]
  congr 1
  funext ⟨final, s'⟩
  simp only [Prod.map, Function.comp_apply, id_eq, Prod.mk.injEq, and_true]
  exact pointState_verdict_isSome F a.index final

private theorem acceptProb_wordVerifier_eq (F : Family I) (a : Instance I)
    [Fact (modulus F a.index).Prime]
    (hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P = acceptProb (Verifier.wordVerifierWith
      (protocol (baseMod F a.index (modulus F a.index)) (F.steps a.index)).verifier
      (protocolCodecs (modulus F a.index) (F.dim a.index) (F.steps a.index))
      (protocolSamplers (modulus F a.index)
        (coinBits (modulus F a.index) (challengeCount F a.index)) (F.dim a.index)
        (F.steps a.index))
      (ofEntry (ofList _ a.row) (ofList _ a.col) 1)) P := by
  simp only [acceptProb, Complexity.Prover.run_eq_runWith, runWith_wordVerifier F a hlen]

private theorem acceptProb_protocol_wordVerifierWith_le {p m t : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) {x₀ : LevelClaim (ZMod p) m}
    (hx₀ : x₀ ∉ levelLang (M ^ 2 ^ t)) (P : Complexity.Prover Unit) :
    acceptProb ((protocol M t).verifier.wordVerifierWith (protocolCodecs p m t)
        (protocolSamplers p (coinBits p (t * (m + 1))) m t) x₀) P ≤
      ((4 * m * t + 1 : ℕ) : ℝ≥0∞) / p := by
  let cw := coinBits p (t * (m + 1))
  calc acceptProb ((protocol M t).verifier.wordVerifierWith (protocolCodecs p m t)
          (protocolSamplers p cw m t) x₀) P
      ≤ acceptProb ((protocol M t).verifier.wordVerifier (protocolCodecs p m t) x₀) P +
          PerChallenge.sum _ (protocolCloseErrors p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m t) :=
        (protocol M t).verifier.acceptProb_wordVerifierWith_le_wordVerifier_add _
          (closeTo_protocolSamplers M cw t) x₀ P
    _ ≤ ((4 * m * t : ℕ) : ℝ≥0∞) / Fintype.card (ZMod p) +
          ((t * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ cw) :=
        add_le_add ((protocol_sound M t).acceptProb_wordVerifier _ hx₀ P)
          (sum_protocolCloseErrors _ m t).le
    _ ≤ ((4 * m * t : ℕ) : ℝ≥0∞) / p + 1 / (p : ℝ≥0∞) := by
        rw [ZMod.card]
        exact add_le_add le_rfl (mul_div_coinBits_le (M := t * (m + 1)) hp.out.pos)
    _ = ((4 * m * t + 1 : ℕ) : ℝ≥0∞) / p := by
        rw [← ENNReal.add_div]
        push_cast
        rfl

/-- **Soundness of the word verifier.** If the entry claim fails modulo the selected prime `p`,
every stateful word prover is accepted with probability at most `(4 * m * t + 1) / p`. -/
theorem acceptProb_wordVerifier_le (F : Family I) (a : Instance I)
    (hbad : a.row.length = F.dim a.index → a.col.length = F.dim a.index →
      (((F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) : ℕ) :
        ZMod (modulus F a.index)) ≠ 1)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P ≤
      ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞) / modulus F a.index := by
  by_cases hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index
  swap
  · have hzero : acceptProb (wordVerifier F a) P = 0 := by
      apply acceptProb_eq_zero P
      simp [wordVerifier, hlen, Complexity.Prover.run_pure]
    rw [hzero]
    exact zero_le
  have : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hx₀ : ofEntry (ofList (F.dim a.index) a.row) (ofList (F.dim a.index) a.col)
      (1 : ZMod (modulus F a.index)) ∉
      levelLang (baseMod F a.index (modulus F a.index) ^ 2 ^ F.steps a.index) := by
    rw [ofEntry_mem_levelLang, baseMod_pow_apply]
    exact hbad hlen.1 hlen.2
  rw [acceptProb_wordVerifier_eq F a hlen P]
  exact acceptProb_protocol_wordVerifierWith_le (baseMod F a.index (modulus F a.index)) hx₀ P

/-- Row sums at most `1` are preserved by powers. -/
private theorem sum_pow_apply_le_one {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℕ}
    (hM : ∀ a, ∑ b, M a b ≤ 1) : ∀ k a, ∑ b, (M ^ k) a b ≤ 1
  | 0, a => by simp [Matrix.one_apply]
  | k + 1, a => by
      rw [pow_succ]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ c, ∑ b, (M ^ k) a c * M c b = ∑ c, (M ^ k) a c * ∑ b, M c b := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ c, (M ^ k) a c * 1 := Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hM c)
        _ ≤ 1 := by simpa only [mul_one] using sum_pow_apply_le_one hM k a

/-- When every row of `F.matrix a.index` sums to at most `1`, a false claim `¬ a.Holds F` with
valid `dim`-length endpoints has matrix power entry `0` at `(a.row, a.col)`. -/
theorem Instance.pow_entry_eq_zero_of_not_holds {F : Family I} {a : Instance I}
    (hrow : ∀ u, ∑ v, F.matrix a.index u v ≤ 1) (ha : ¬ a.Holds F)
    (h1 : a.row.length = F.dim a.index) (h2 : a.col.length = F.dim a.index) :
    (F.matrix a.index ^ 2 ^ F.steps a.index)
      (ofList (F.dim a.index) a.row) (ofList (F.dim a.index) a.col) = 0 := by
  have hle : (F.matrix a.index ^ 2 ^ F.steps a.index)
      (ofList (F.dim a.index) a.row) (ofList (F.dim a.index) a.col) ≤ 1 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
      (sum_pow_apply_le_one hrow _ _)
  have hne : (F.matrix a.index ^ 2 ^ F.steps a.index)
      (ofList (F.dim a.index) a.row) (ofList (F.dim a.index) a.col) ≠ 1 :=
    fun h => ha ⟨h1, h2, h⟩
  omega

/-- **Soundness `1 / 4`** for families whose matrices have row sums at most `1` (for instance,
deterministic transition matrices): every stateful word prover is accepted on a false entry claim
with probability at most `1 / 4`. -/
theorem acceptProb_wordVerifier_le_quarter (F : Family I) (a : Instance I)
    (hrow : ∀ u, ∑ v, F.matrix a.index u v ≤ 1) (ha : ¬ a.Holds F)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P ≤ 1 / 4 := by
  obtain ⟨hprime, hgt⟩ := modulus_spec F a.index
  have : Fact (1 < modulus F a.index) := ⟨hprime.one_lt⟩
  refine (acceptProb_wordVerifier_le F a (fun h1 h2 => ?_) P).trans ?_
  · rw [Instance.pow_entry_eq_zero_of_not_holds hrow ha h1 h2, Nat.cast_zero]
    exact zero_ne_one
  · refine ENNReal.div_le_of_le_mul ?_
    calc ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞)
        = 4⁻¹ * (4 * ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 1 / 4 * modulus F a.index := by
          rw [one_div]
          gcongr
          exact_mod_cast (show 4 * (4 * F.dim a.index * F.steps a.index + 1) ≤ modulus F a.index
            by rw [show 4 * (4 * F.dim a.index * F.steps a.index + 1) =
              16 * F.dim a.index * F.steps a.index + 4 by ring]; omega)

/-- **Perfect completeness of the word verifier**: on a true entry claim, a computationally
unbounded honest prover is accepted with probability `1`. -/
theorem exists_acceptProb_wordVerifier_eq_one (F : Family I) (a : Instance I) (ha : a.Holds F) :
    ∃ P : Complexity.Prover Unit, acceptProb (wordVerifier F a) P = 1 := by
  obtain ⟨h1, h2, hentry⟩ := ha
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hx₀ : ofEntry (ofList _ a.row) (ofList _ a.col) (1 : ZMod (modulus F a.index)) ∈
      levelLang (baseMod F a.index (modulus F a.index) ^ 2 ^ F.steps a.index) := by
    rw [ofEntry_mem_levelLang, baseMod_pow_apply, hentry, Nat.cast_one]
  exact ⟨_, (acceptProb_wordVerifier_eq F a ⟨h1, h2⟩ _).trans
    (acceptProb_wordVerifierWith_honestWordProver (protocol_complete _ _)
      (challengesLawful_protocolCodecs _ _) (suppSub_protocolSamplers _ _ _) hx₀
      (validStrat_protocol _ _ _))⟩

/-! ### Verifier clock -/

section Runtime

open ComputableInPolyTime

/-- The deterministic update of a line test is polynomial-time. -/
private lemma lineExec_post_pt {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {st : α → PointState} (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hst : ComputableInPolyTime st encIn encPointState) :
    ComputableInPolyTime
      (fun u : (((α × WordState) × List Bool) × ℕ) × List Bool =>
        (⟨lineMod (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1)
            ((st u.1.1.1.1).point.take (m u.1.1.1.1) ++ u.1.1.1.2.challenges)
            (u.1.1.1.2.challenges ++ ((st u.1.1.1.1).point.drop (m u.1.1.1.1)).take (m u.1.1.1.1))
            u.1.2,
          evalCoeffListMod (p u.1.1.1.1) u.1.2
            (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2),
          u.1.1.1.2.ok && decide (evalCoeffListMod (p u.1.1.1.1) 0
              (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2) *
            evalCoeffListMod (p u.1.1.1.1) 1
              (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2) %
              p u.1.1.1.1 = u.1.1.1.2.claim % p u.1.1.1.1)⟩ : PointState))
      (encProd (encProd (encProd (encProd encIn encWordState) encBits) encNat) encBits)
      encPointState := by
  have hu1 := fst (encProd (encProd (encProd encIn encWordState) encBits) encNat) encBits
  have hu11 := (fst (encProd (encProd encIn encWordState) encBits) encNat).comp hu1
  have hu111 := (fst (encProd encIn encWordState) encBits).comp hu11
  have ha := (fst encIn encWordState).comp hu111
  have hsc := (snd encIn encWordState).comp hu111
  have hp' := hp.comp ha
  have hm' := hm.comp ha
  have h2m := unary_add' hm' hm'
  have hpt := encPointState_point_polyTime (hst.comp ha)
  have hch := Sumcheck.encWordState_challenges_polyTime hsc
  have ht := (snd (encProd (encProd encIn encWordState) encBits) encNat).comp hu1
  have hrs := decodeResidues_pt hp' h2m ((snd (encProd encIn encWordState) encBits).comp hu11)
  exact encPointState_mk_polyTime
    (lineMod_pt hp' h2m ((listAppend encNat).comp ((listTakeWithInput hpt hm').prod hch))
      ((listAppend encNat).comp (hch.prod (listTakeWithInput (listDropWithInput hpt hm') hm'))) ht)
    (ComputableInPolyTime.evalCoeffListMod hp' ht hrs)
    (bool_and' (Sumcheck.encWordState_ok_polyTime hsc)
      (decide_eq' (binary_mod' (binary_mul'
        (ComputableInPolyTime.evalCoeffListMod hp' (const 0) hrs)
        (ComputableInPolyTime.evalCoeffListMod hp' (const 1) hrs)) hp')
        (binary_mod' (Sumcheck.encWordState_claim_polyTime hsc) hp')))

/-- Selected prime modulus on instances is polynomial-time computable in binary. -/
lemma modulus_polyTime (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI) :
    ComputableInPolyTime (fun a : Instance I => modulus F a.index) (encInstance I encI)
      encNat :=
  let hidx := encInstance_index_polyTime I encI (id' (encIn := encInstance I encI))
  unary_to_binary.comp (unary_bertrandPrime
    (unary_add' (unary_mul' (unary_mul' (const 16) (hF.dim.comp hidx)) (hF.steps.comp hidx))
      (const 4)))

/-- One level runs in strict oracle-polynomial time, for a binary modulus, a unary coin width
and a unary number of address bits. -/
private lemma isOraclePPTOn_levelExec {α : Type} {encIn : α ↪ List Bool} {p cw m : α → ℕ}
    {st : α → PointState} (hp : ComputableInPolyTime p encIn encNat)
    (hcw : ComputableInPolyTime cw encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hst : ComputableInPolyTime st encIn encPointState) :
    IsOraclePPTOn encIn encPointState (fun a => levelExec (p a) (cw a) (m a) (st a)) := by
  have hinit : ComputableInPolyTime (fun a => (⟨[], (st a).value, (st a).ok⟩ : WordState))
      encIn encWordState :=
    Sumcheck.encWordState_mk_polyTime (const []) (encPointState_value_polyTime hst)
      (encPointState_ok_polyTime hst)
  have hloop := iterate_sumcheckStep_ppt hp hcw hm hinit fun _ => rfl
  have hline : IsOraclePPTOn (encProd encIn encWordState) encPointState
      (fun q => lineExec (p q.1) (cw q.1) (m q.1) (st q.1) q.2) := by
    have hm1 := hm.comp (fst encIn encWordState)
    unfold lineExec
    exact polyChallengeRound_ppt (hp.comp (fst _ _)) (hm1.unary_add' hm1) (hcw.comp (fst _ _))
      ((lineExec_post_pt hp hm hst).isOraclePPTOn (Operation := Unit))
  exact hloop.bind_with hline

/-- The `t` levels of the word verifier run in strict oracle-polynomial time when the number of
address bits and the number of squarings are polynomial-time computable in unary. -/
private lemma wordLoop_ppt (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI) :
    IsOraclePPTOn (encInstance I encI) encPointState
      (fun a => OracleComp.iterate (F.steps a.index)
        (levelExec (modulus F a.index) (coinBits (modulus F a.index) (challengeCount F a.index))
          (F.dim a.index)) (startState a)) := by
  let E := encInstance I encI
  have hidx := encInstance_index_polyTime I encI (id' (encIn := E))
  have hm := hF.dim.comp hidx
  have ht := hF.steps.comp hidx
  have hp := modulus_polyTime F hF
  have hcw := coinBits_pt hp (unary_to_binary.comp (unary_mul' ht (unary_add' hm (const 1))))
  have hsmall (v : ℕ) (hv : v ≤ 1) (q : ℕ) : (encNat v).length ≤ (encNat q).length + 1 := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size hv).trans (by simp)
  have _hMod := hp.polyBounded_length
  exact (IsOraclePPTOn.iterateWith_spec ht
    (encPointState_mk_polyTime ((map (unary_to_binary.comp bool_toUnary)).comp
      (bitsToList.comp (bitsAppend (encInstance_row_polyTime I encI id')
        (encInstance_col_polyTime I encI id')))) (const 1) (const true))
    (isOraclePPTOn_levelExec (hp.comp (fst E encPointState)) (hcw.comp (fst E encPointState))
      (hm.comp (fst E encPointState)) (snd E encPointState))
    (fun a _ st => st.point.length ≤ F.dim a.index + F.dim a.index + (a.row.length + a.col.length) ∧
      (∀ v ∈ st.point, (encNat v).length ≤ (encNat (modulus F a.index)).length + 1) ∧
      (encNat st.value).length ≤ (encNat (modulus F a.index)).length + 1)
    (fun a => ⟨by simp, fun v hv => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      exact hsmall _ (by cases b <;> simp) _, hsmall 1 le_rfl _⟩)
    (fun a _ st _ _ next hnext => by
      obtain ⟨hl, hv, hval⟩ := levelExec_bounds (modulus_spec F a.index).1.pos st next hnext
      exact ⟨hl ▸ Nat.le_add_right _ _, fun v h => (hv v h).trans (Nat.le_succ _), hval⟩)
    (size := fun a =>
      2 * ((F.dim a.index + F.dim a.index + (a.row.length + a.col.length)) *
        (2 * ((encNat (modulus F a.index)).length + 1) + 1)) +
      2 * ((encNat (modulus F a.index)).length + 1) + 16)
    (by growth_poly)
    (fun a _ st _ hst => by
      have := length_encList_le_mul encNat hst.1 hst.2.1
      have := hst.2.2
      simp only [encPointState_apply, encPointStateFields, encNatList, length_encProd,
        encBool_apply, List.length_singleton]
      omega)).1

/-- **The word verifier runs in strict oracle-polynomial time** when the number of address bits
and the number of squarings are polynomial-time computable in unary from the family index and the
evaluator of the multilinear extension is polynomial-time. -/
theorem isOraclePPTOn_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) := by
  let E := encInstance I encI
  have hm := hF.dim.comp (encInstance_index_polyTime I encI (id' (encIn := E)))
  have h1 := fst E encPointState
  have h2 := snd E encPointState
  have hp1 := (modulus_polyTime F hF).comp h1
  exact IsOraclePPTOn.ite
    ((bool_and' (decide_eq' (length_bits_comp (encInstance_row_polyTime I encI id')) hm)
      (decide_eq' (length_bits_comp (encInstance_col_polyTime I encI id')) hm)).of_enc_eq
      (g := fun a : Instance I =>
        decide (a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index))
      fun _ => congrArg encBool (by simp only [Bool.decide_and, Function.comp_apply]))
    ((wordLoop_ppt F hF).map_with
      (bool_and' (encPointState_ok_polyTime h2)
        (decide_eq' (binary_mod' (hF.evalBase.comp ((encInstance_index_polyTime I encI h1).prod
          (hp1.prod (encPointState_point_polyTime h2)))) hp1)
          (binary_mod' (encPointState_value_polyTime h2) hp1))))
    ((const false).isOraclePPTOn (Operation := Unit))

/-- **Interactive proof for entries of matrix powers.** For a family of matrices with row sums at
most `1` (such as deterministic transition matrices), with the number of address bits and of
squarings computable in unary and a polynomial-time evaluator of the multilinear extensions, the
word verifier is strict oracle-polynomial-time, accepts every true entry claim with probability
`1`, and accepts every false one with probability at most `1 / 4`. -/
theorem isInteractiveProof_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι a, ∑ b, F.matrix ι a b ≤ 1) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) ∧
      IsInteractiveProof (wordVerifier F) {a | a.Holds F} 1 (1 / 4) :=
  ⟨isOraclePPTOn_wordVerifier F hF,
    ⟨fun a ha => (exists_acceptProb_wordVerifier_eq_one F a ha).imp fun _ h => h.ge,
      fun a ha P => acceptProb_wordVerifier_le_quarter F a (hrow a.index) ha P⟩⟩

/-- Entry claims of powers of matrices with row sums at most `1` are in `IP`, under the
efficiency hypotheses of `isInteractiveProof_wordVerifier`. -/
theorem mem_IP (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI)
    (hrow : ∀ ι a, ∑ b, F.matrix ι a b ≤ 1) :
    {a | a.Holds F} ∈ IP (encInstance I encI) :=
  let h := isInteractiveProof_wordVerifier F hF hrow
  mem_IP_of h.1 h.2 (ENNReal.div_le_of_le_mul (by norm_num))
    (ENNReal.div_le_div_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) 1)

end Runtime

/-! ### History-based provers -/

section HistoryProver

open Cslib.Complexity.Interaction (History)

/-- The challenges announced in a history of the word verifier: the messages at odd positions,
decoded as binary naturals. -/
@[expose] def historyChallenges : History → List ℕ
  | [] => []
  | [_] => []
  | _ :: (q, _) :: h => Decoder.nat.decode q :: historyChallenges h

/-- Appending one request-and-challenge pair appends the decoded challenge to
`historyChallenges` whenever the prior history has even length. -/
theorem historyChallenges_append_pair : ∀ (h : History), Even h.length →
    ∀ (q₁ q₂ w₁ w₂ : List Bool),
    historyChallenges (h ++ [(q₁, w₁), (q₂, w₂)]) =
      historyChallenges h ++ [Decoder.nat.decode q₂]
  | [], _, _, _, _, _ => rfl
  | [_], hh, _, _, _, _ => by simp at hh
  | _ :: (_, _) :: h, hh, q₁, q₂, w₁, w₂ => by
    simp only [List.length_cons, Nat.even_add_one, not_not] at hh
    simp only [List.cons_append, historyChallenges, historyChallenges_append_pair h hh]

/-- The number of extracted challenges is half the history length. -/
theorem length_historyChallenges : ∀ (h : History), (historyChallenges h).length = h.length / 2
  | [] => rfl
  | [_] => by simp [historyChallenges]
  | _ :: (_, _) :: h => by
    simp only [historyChallenges, List.length_cons, length_historyChallenges h]
    omega

private theorem historyChallenges_round {h : History} {n k : ℕ} {cs : List ℕ}
    (hlen : h.length = 2 * (n + k)) (hdrop : (historyChallenges h).drop n = cs)
    (q w₁ w₂ : List Bool) (c : ℕ) :
    n ≤ (historyChallenges h).length ∧ cs.length = k ∧
      historyChallenges (h ++ [(q, w₁), (encNat c, w₂)]) = historyChallenges h ++ [c] := by
  have hcs : (historyChallenges h).length = n + k := by
    rw [length_historyChallenges, hlen]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hdrop, List.length_drop, hcs]
    omega
  · rw [historyChallenges_append_pair _ ⟨n + k, by omega⟩, Decoder.nat.decode_enc]

/-- One level of the verifier's point update: the line from `(u, z)` to `(z, v)` at `t`, for the
current point `(u, v)` and the level's challenges `z ++ [t]`. -/
@[expose] def nextPoint (p m : ℕ) (pt cs : List ℕ) : List ℕ :=
  lineMod p (m + m) (pt.take m ++ cs.take m) (cs.take m ++ (pt.drop m).take m) (cs.getD m 0)

/-- The point after `ℓ` levels with challenges `cs`, in chunks of `m + 1`, from the start
point `pt`. -/
@[expose] def levelPoint (p m : ℕ) (pt cs : List ℕ) : ℕ → List ℕ
  | 0 => pt
  | ℓ + 1 => nextPoint p m (levelPoint p m pt cs ℓ) ((cs.drop ((m + 1) * ℓ)).take (m + 1))

/-- Appending later challenges does not change `levelPoint` at earlier levels. -/
theorem levelPoint_append (p m : ℕ) (pt cs e : List ℕ) :
    ∀ ℓ, (m + 1) * ℓ ≤ cs.length → levelPoint p m pt (cs ++ e) ℓ = levelPoint p m pt cs ℓ
  | 0, _ => rfl
  | ℓ + 1, h => by
    have h' : (m + 1) * ℓ + (m + 1) ≤ cs.length := by rw [mul_add, mul_one] at h; exact h
    rw [levelPoint, levelPoint, levelPoint_append p m pt cs e ℓ (by omega),
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem mem_support_run_iterate {σ : Type} (P : Complexity.Prover Unit)
    (step : σ → FunctionOracleComp Unit σ) (Inv : ℕ → σ → P.State → Prop) :
    ∀ (n : ℕ) (x : σ) (s : P.State), Inv 0 x s →
      (∀ i y u, i < n → Inv i y u → ∀ z ∈ (P.run (step y) u).support, Inv (i + 1) z.1 z.2) →
      ∀ z ∈ (P.run (OracleComp.iterate n step x) s).support, Inv n z.1 z.2
  | 0, x, s, h0, _, z, hz => by
    rw [OracleComp.iterate_zero, Complexity.Prover.run_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact h0
  | n + 1, x, s, h0, hstep, z, hz => by
    rw [OracleComp.iterate_succ, Complexity.Prover.run_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact hstep n y.1 y.2 (by omega) (mem_support_run_iterate P step Inv n x s h0
      (fun i y u hi => hstep i y u (by omega)) y hy) z hz

private theorem mem_support_run_requestRound {σ : Type}
    (reply : History → List Bool → List Bool) (L : ℕ) (S : ProbComp ℕ)
    (f : List Bool → ℕ → σ) (h : History) (z : σ × History)
    (hz : z ∈ ((Prover.ofHistoryFun reply).run
      ((List.take L <$> ProbOracleComp.query ((), [])) >>= fun raw =>
        ProbOracleComp.sample S >>= fun c =>
          (List.take 0 <$> ProbOracleComp.query ((), encNat c)) >>= fun _ =>
            (pure (f raw c) : FunctionOracleComp Unit σ)) h).support) :
    ∃ c ∈ (ProbComp.eval S).support, z.1 = f ((reply h []).take L) c ∧
      z.2 = h ++ [([], reply h []), (encNat c, reply (h ++ [([], reply h [])]) (encNat c))] := by
  simp only [Complexity.Prover.run_bind, Complexity.Prover.run_map,
    Complexity.Prover.run_query, Complexity.Prover.run_sample, Complexity.Prover.run_pure,
    StateT.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
    Prover.ofHistoryFun, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq] at hz
  rcases hz with ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨c, hc, rfl, List.append_assoc _ _ _⟩

/-- Every execution of `wordVerifier F a` against any history-based prover with replies of length
at most `B` exchanges at most `2 * F.steps a.index * (F.dim a.index + 1)` messages, with every
verifier message bounded in length by `(encNat (modulus F a.index)).length` and every prover reply
by `B`. -/
theorem support_run_wordVerifier_ofHistoryFun_bounds (F : Family I) (a : Instance I)
    (reply : History → List Bool → List Bool) {B : ℕ}
    (hB : ∀ h msg, (reply h msg).length ≤ B)
    {out : Bool × History}
    (hout : out ∈ ((Prover.ofHistoryFun reply).run (wordVerifier F a) []).support) :
    out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
      ∀ e ∈ out.2, e.1.length ≤ (encNat (modulus F a.index)).length ∧ e.2.length ≤ B := by
  set p := modulus F a.index
  have hp : 0 < p := (modulus_spec F a.index).1.pos
  have hStep : ∀ (cw L : ℕ) {σ : Type} (f : List Bool → ℕ → σ) (k : ℕ) (h : History)
      (z : σ × History),
      h.length ≤ k → (∀ e ∈ h, e.1.length ≤ (encNat p).length ∧ e.2.length ≤ B) →
      z ∈ ((Prover.ofHistoryFun reply).run
        ((List.take L <$> ProbOracleComp.query ((), [])) >>= fun raw =>
          ProbOracleComp.sample (sampleModNat cw p) >>= fun c =>
            (List.take 0 <$> ProbOracleComp.query ((), encNat c)) >>= fun _ =>
              (pure (f raw c) : FunctionOracleComp Unit σ)) h).support →
      z.2.length ≤ k + 2 ∧ ∀ e ∈ z.2, e.1.length ≤ (encNat p).length ∧ e.2.length ≤ B := by
    intro cw L σ f k h z hlen he hz
    obtain ⟨c, hc, -, hz2⟩ := mem_support_run_requestRound reply L (sampleModNat cw p) f h z hz
    have hclen : (encNat c).length ≤ (encNat p).length :=
      length_encNat_mono (lt_of_mem_support_sampleModNat hp hc).le
    rw [hz2]
    refine ⟨by simp; omega, fun e hm => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | rfl | rfl
    · exact he e hm
    · exact ⟨Nat.zero_le _, hB _ _⟩
    · exact ⟨hclen, hB _ _⟩
  unfold wordVerifier at hout
  by_cases hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index
  · simp only [hlen.1, hlen.2, and_self, decide_true, ↓reduceIte, Complexity.Prover.run_map,
      PMF.mem_support_map_iff] at hout
    obtain ⟨⟨final, hfin⟩, hmem, rfl⟩ := hout
    let Inv (ℓ : ℕ) (_ : PointState) (h : History) : Prop :=
      h.length ≤ 2 * ℓ * (F.dim a.index + 1) ∧
        ∀ e ∈ h, e.1.length ≤ (encNat p).length ∧ e.2.length ≤ B
    exact mem_support_run_iterate (Prover.ofHistoryFun reply) _ Inv (F.steps a.index)
      (startState a) [] ⟨by simp, by simp⟩
      (fun ℓ st h _ hinv z hz => by
        rw [levelExec, Complexity.Prover.run_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨y, hy, hz⟩ := hz
        let RInv (j : ℕ) (_ : WordState) (h' : History) : Prop :=
          h'.length ≤ 2 * ℓ * (F.dim a.index + 1) + 2 * j ∧
            ∀ e ∈ h', e.1.length ≤ (encNat p).length ∧ e.2.length ≤ B
        have hyinv := mem_support_run_iterate (Prover.ofHistoryFun reply) _ RInv (F.dim a.index)
          ⟨[], st.value, st.ok⟩ h ⟨by simpa using hinv.1, hinv.2⟩
          (fun j sc h' _ h'inv w hw => by
            have := hStep _ _ (fun raw r => sc.advance p (decodeResidues p 2 raw) r)
              (2 * ℓ * (F.dim a.index + 1) + 2 * j) h' w h'inv.1 h'inv.2 hw
            exact ⟨by omega, this.2⟩) y hy
        have hline := hStep _ _ _ _ y.2 z hyinv.1 hyinv.2 hz
        have hstep_len : 2 * ℓ * (F.dim a.index + 1) + 2 * F.dim a.index + 2 =
            2 * (ℓ + 1) * (F.dim a.index + 1) := by ring
        exact ⟨by omega, hline.2⟩) (final, hfin) hmem
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, Complexity.Prover.run_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨Nat.zero_le _, by simp⟩

/-- Total two-way transcript communication bound for `wordVerifier F a` against any history-based
prover with replies of bit-length at most `B`. -/
theorem twoWayComm_wordVerifier_ofHistoryFun_le (F : Family I) (a : Instance I)
    (reply : History → List Bool → List Bool) {B : ℕ}
    (hB : ∀ h msg, (reply h msg).length ≤ B)
    {out : Bool × History}
    (hout : out ∈ ((Prover.ofHistoryFun reply).run (wordVerifier F a) []).support) :
    (out.2.map fun e => e.1.length + e.2.length).sum ≤
      2 * F.steps a.index * (F.dim a.index + 1) * ((encNat (modulus F a.index)).length + B) := by
  obtain ⟨hlen, he⟩ := support_run_wordVerifier_ofHistoryFun_bounds F a reply hB hout
  refine (List.sum_le_length_nsmul (out.2.map fun e => e.1.length + e.2.length)
      ((encNat (modulus F a.index)).length + B) fun x hx => ?_).trans ?_
  · obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hx
    exact Nat.add_le_add (he e hem).1 (he e hem).2
  · simpa only [List.length_map, smul_eq_mul] using Nat.mul_le_mul_right _ hlen

private def LevelInv (F : Family I) (a : Instance I) (p : ℕ) [Fact p.Prime]
    (ℓ : ℕ) (st : PointState) (h : History) : Prop :=
  h.length = 2 * ((F.dim a.index + 1) * ℓ) ∧
    (∀ c ∈ historyChallenges h, c < p) ∧
    levelPoint p (F.dim a.index) (startState a).point (historyChallenges h) ℓ = st.point ∧
    st.ok = true ∧ st.point.length = F.dim a.index + F.dim a.index ∧
    LevelClaim.ofPoint (vecOfList p (F.dim a.index + F.dim a.index) st.point) (st.value : ZMod p) ∈
      levelLang (baseMod F a.index p ^ 2 ^ (F.steps a.index - ℓ))

private def RoundInv (F : Family I) (a : Instance I) (p : ℕ) [Fact p.Prime]
    (ℓ : ℕ) (st : PointState) (k : ℕ) (sc : WordState) (h : History) : Prop :=
  h.length = 2 * ((F.dim a.index + 1) * ℓ + k) ∧
    (∀ c ∈ historyChallenges h, c < p) ∧
    levelPoint p (F.dim a.index) (startState a).point (historyChallenges h) ℓ = st.point ∧
    (historyChallenges h).drop ((F.dim a.index + 1) * ℓ) = sc.challenges ∧
    sc.ok = true ∧ st.point.length = F.dim a.index + F.dim a.index ∧
    (sc.claim : ZMod p) = Sumcheck.partialSum
      (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
        (vecOfList p (F.dim a.index + F.dim a.index) st.point))
      (vecOfList p k sc.challenges)

private theorem levelInv_zero (F : Family I) (a : Instance I) (p : ℕ) [Fact p.Prime]
    (h1 : a.row.length = F.dim a.index) (h2 : a.col.length = F.dim a.index)
    (hentry : (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) = 1) :
    LevelInv F a p 0 (startState a) [] := by
  refine ⟨rfl, by simp only [historyChallenges, List.not_mem_nil, false_implies, implies_true],
    rfl, rfl, by simp only [startState, List.length_map, List.length_append, h1, h2], ?_⟩
  simp only [startState, Nat.cast_one, Nat.sub_zero]
  rw [vecOfList_startState _ a h1 h2]
  exact (ofEntry_mem_levelLang _ _ _ _).mpr (by rw [baseMod_pow_apply, hentry, Nat.cast_one])

private theorem roundInv_zero (F : Family I) (a : Instance I) (p : ℕ) [Fact p.Prime]
    {ℓ : ℕ} (hℓ : ℓ < F.steps a.index) {st : PointState} {h : History}
    (hinv : LevelInv F a p ℓ st h) : RoundInv F a p ℓ st 0 ⟨[], st.value, st.ok⟩ h := by
  obtain ⟨hlen, hclt, hpt, hok, hptlen, hval⟩ := hinv
  have hcs : (historyChallenges h).length = (F.dim a.index + 1) * ℓ := by
    rw [length_historyChallenges, hlen]
    omega
  refine ⟨by rw [hlen, add_zero], hclt, hpt, List.drop_eq_nil_of_le hcs.le, hok, hptlen, ?_⟩
  have hpow : baseMod F a.index p ^ 2 ^ (F.steps a.index - ℓ) =
      baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ) *
        baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ) := by
    rw [show F.steps a.index - ℓ = F.steps a.index - 1 - ℓ + 1 by omega, pow_succ, pow_mul, sq]
  rw [hpow, ← mem_language_rel_zero] at hval
  obtain ⟨_, hval⟩ := hval
  have hel : vecOfList p 0 [] = Fin.elim0 := funext fun j => j.elim0
  rw [hel]
  exact hval.symm

private theorem roundInv_succ (F : Family I) (a : Instance I) (p : ℕ) [hp : Fact p.Prime]
    (reply : History → List Bool → List Bool) {ℓ k : ℕ} (hk : k < F.dim a.index)
    {st : PointState} {sc : WordState} {h : History}
    (hinv : RoundInv F a p ℓ st k sc h) (cw : ℕ)
    (hcs : ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < p) ∧
      reply h [] = encodeResidues p cs ∧
      Polynomial.ofNatCoeffList p cs =
        Sumcheck.roundPoly
          (summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
            (vecOfList p (F.dim a.index + F.dim a.index) st.point))
          (vecOfList p k sc.challenges))
    (z : WordState × History)
    (hz : z ∈ ((Prover.ofHistoryFun reply).run (sumcheckStep p cw sc) h).support) :
    RoundInv F a p ℓ st (k + 1) z.1 z.2 := by
  unfold RoundInv at hinv ⊢
  obtain ⟨hlen, hclt, hpt, hdrop, hok, hptlen, hclaim⟩ := hinv
  obtain ⟨cs, hcslen, hcslt, hreply, hpoly⟩ := hcs
  obtain ⟨r, hr, h1, h2⟩ := mem_support_run_requestRound reply _ _
    (fun raw r => sc.advance p (decodeResidues p 2 raw) r) h z hz
  let P := summandAt (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))
    (vecOfList p (F.dim a.index + F.dim a.index) st.point)
  obtain ⟨hle, hsclen, hhist⟩ := historyChallenges_round hlen hdrop [] (reply h []) _ r
  rw [← h2] at hhist
  have hdeg := Sumcheck.natDegree_roundPoly_le 2 P (fun j => degreeOf_summand_le _ _ _ j) hk
    (vecOfList p k sc.challenges)
  have hdec' : Polynomial.ofCoeffList ((decodeResidues p 2
      ((reply h []).take (polyLimit p 2))).map (Nat.cast : ℕ → ZMod p)) =
      Sumcheck.roundPoly P (vecOfList p k sc.challenges) := by
    change Polynomial.ofNatCoeffList p (decodeResidues p 2 ((reply h []).take (polyLimit p 2))) = _
    rw [hreply, ofNatCoeffList_decodeResidues_take_encodeResidues hp.out.pos 2 hcslt hcslen, hpoly]
  refine ⟨?_, ?_, ?_, ?_, ?_, hptlen, ?_⟩
  · rw [h2, List.length_append, List.length_cons, List.length_cons, List.length_nil, hlen]
    omega
  · intro c hc
    rw [hhist, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hclt c hc
    · exact lt_of_mem_support_sampleModNat hp.out.pos hr
  · rw [hhist, levelPoint_append _ _ _ _ _ _ hle, hpt]
  · rw [hhist, List.drop_append_of_le_length hle, hdrop, h1]
    rfl
  · rw [h1, WordState.advance_ok_iff (d := 2) _ _ _ (by rw [hdec']; exact hdeg), hdec']
    exact ⟨hok, hdeg, (Sumcheck.roundPoly_eval_zero_add_one P hk _).trans hclaim.symm⟩
  · rw [h1]
    change ((evalCoeffListMod p r _ : ℕ) : ZMod p) =
      Sumcheck.partialSum P (vecOfList p (k + 1) (sc.challenges ++ [r]))
    rw [Polynomial.natCast_evalCoeffListMod, hdec', Sumcheck.eval_roundPoly_eq,
      vecOfList_append_singleton hsclen]

private theorem levelInv_of_roundInv (F : Family I) (a : Instance I) (p : ℕ) [hp : Fact p.Prime]
    (reply : History → List Bool → List Bool) {ℓ : ℕ} (hℓ : ℓ < F.steps a.index)
    {st : PointState} {sc : WordState} {h : History}
    (hinv : RoundInv F a p ℓ st (F.dim a.index) sc h) (cw : ℕ)
    (hcs : ∃ cs : List ℕ, cs.length ≤ F.dim a.index + F.dim a.index + 1 ∧
      (∀ c ∈ cs, c < p) ∧ reply h [] = encodeResidues p cs ∧
      Polynomial.ofNatCoeffList p cs =
        restrictLine
          (vecOfList p (F.dim a.index + F.dim a.index)
            (st.point.take (F.dim a.index) ++ sc.challenges))
          (vecOfList p (F.dim a.index + F.dim a.index)
            (sc.challenges ++ (st.point.drop (F.dim a.index)).take (F.dim a.index)))
          (table (baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ))))
    (z : PointState × History)
    (hz : z ∈ ((Prover.ofHistoryFun reply).run (lineExec p cw (F.dim a.index) st sc) h).support) :
    LevelInv F a p (ℓ + 1) z.1 z.2 := by
  unfold RoundInv at hinv
  unfold LevelInv
  obtain ⟨hlen, hclt, hpt, hdrop, hok, hptlen, hclaim⟩ := hinv
  obtain ⟨cs, hcslen, hcslt, hreply, hpoly⟩ := hcs
  let m := F.dim a.index
  let N := baseMod F a.index p ^ 2 ^ (F.steps a.index - 1 - ℓ)
  obtain ⟨c, hc, h1, h2⟩ := mem_support_run_requestRound reply (polyLimit p (m + m))
    (sampleModNat cw p) (fun raw c => (⟨lineMod p (m + m) (st.point.take m ++ sc.challenges)
        (sc.challenges ++ (st.point.drop m).take m) c,
      evalCoeffListMod p c (decodeResidues p (m + m) raw),
      sc.ok && decide (evalCoeffListMod p 0 (decodeResidues p (m + m) raw) *
        evalCoeffListMod p 1 (decodeResidues p (m + m) raw) % p = sc.claim % p)⟩ : PointState))
    h z hz
  obtain ⟨hle, hsclen, hhist⟩ := historyChallenges_round hlen hdrop [] (reply h []) _ c
  rw [← h2] at hhist
  let xEnd : LevelEnd (ZMod p) m :=
    ⟨vecOfList p (m + m) st.point, ⟨vecOfList p m sc.challenges, (sc.claim : ZMod p)⟩⟩
  have hl : xEnd.left = vecOfList p (m + m) (st.point.take m ++ sc.challenges) := by
    rw [vecOfList_append (List.length_take_of_le ((Nat.le_add_right m m).trans_eq hptlen.symm)),
      vecOfList_take_castAdd]
  have hr : xEnd.right = vecOfList p (m + m) (sc.challenges ++ (st.point.drop m).take m) := by
    rw [vecOfList_append hsclen, vecOfList_drop_natAdd]
  have hq : ∀ x : ℕ, ((evalCoeffListMod p x (decodeResidues p (m + m)
      ((reply h []).take (polyLimit p (m + m)))) : ℕ) : ZMod p) =
      (restrictLine xEnd.left xEnd.right (table N)).eval (x : ZMod p) := fun x => by
    rw [Polynomial.natCast_evalCoeffListMod]
    change (Polynomial.ofNatCoeffList p _).eval (x : ZMod p) = _
    rw [hreply, ofNatCoeffList_decodeResidues_take_encodeResidues hp.out.pos (m + m)
      hcslt hcslen, hpoly, ← hl, ← hr]
  rcases z with ⟨z1, z2⟩
  dsimp only at h1 h2 hhist ⊢
  subst h1
  refine ⟨?_, ?_, ?_, ?_, length_lineMod .., ?_⟩
  · rw [h2, List.length_append, List.length_cons, List.length_cons, List.length_nil, hlen]
    ring
  · intro r hr'
    rw [hhist, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact hclt r hr'
    · exact lt_of_mem_support_sampleModNat hp.out.pos hc
  · rw [hhist, levelPoint, levelPoint_append _ _ _ _ _ _ hle, hpt,
      List.drop_append_of_le_length hle, hdrop,
      List.take_of_length_le ((List.length_append ..).trans (congrArg (· + 1) hsclen)).le,
      nextPoint, List.take_append_of_le_length hsclen.ge, List.take_of_length_le hsclen.le,
      List.getD_eq_getElem?_getD, List.getElem?_append_right hsclen.le, hsclen, Nat.sub_self]
    rfl
  · simp only [hok, Bool.true_and, decide_eq_true_eq]
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hq 0, hq 1, Nat.cast_zero, Nat.cast_one,
      eval_restrictLine_mul]
    exact (mem_endLang N xEnd).mp ⟨(), hclaim.symm⟩
  · simp only [levelLang, Set.mem_ofPred_eq, LevelClaim.point, LevelClaim.value]
    rw [show F.steps a.index - (ℓ + 1) = F.steps a.index - 1 - ℓ by omega, vecOfList_lineMod,
      hq c, ← hl, ← hr, eval_restrictLine]

/-- **Perfect completeness for any honest history-based prover**: if `reply` answers every sumcheck
request of level `ℓ < t` with `≤ 3` residues below `p` representing the honest round polynomial and
every line request with `≤ 2 * m + 1` residues below `p` representing the honest line restriction,
then `Prover.ofHistoryFun reply` is accepted by `wordVerifier F a` with probability `1` on every
true entry claim `a.Holds F`. -/
theorem acceptProb_wordVerifier_of_honestHistory (F : Family I) (a : Instance I)
    (ha : a.Holds F) (reply : History → List Bool → List Bool)
    (hsc : ∀ (h : History) (ℓ k : ℕ), ℓ < F.steps a.index → k < F.dim a.index →
      h.length = 2 * ((F.dim a.index + 1) * ℓ + k) →
      (∀ c ∈ historyChallenges h, c < modulus F a.index) →
      haveI : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
      ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < modulus F a.index) ∧
        reply h [] = encodeResidues (modulus F a.index) cs ∧
        Polynomial.ofNatCoeffList (modulus F a.index) cs =
          Sumcheck.roundPoly
            (summandAt (((F.matrix a.index).map (Nat.cast : ℕ → ZMod (modulus F a.index))) ^
                2 ^ (F.steps a.index - 1 - ℓ))
              (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
                (levelPoint (modulus F a.index) (F.dim a.index)
                  ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ)))
            (vecOfList (modulus F a.index) k
              ((historyChallenges h).drop ((F.dim a.index + 1) * ℓ))))
    (hline : ∀ (h : History) (ℓ : ℕ), ℓ < F.steps a.index →
      h.length = 2 * ((F.dim a.index + 1) * ℓ + F.dim a.index) →
      (∀ c ∈ historyChallenges h, c < modulus F a.index) →
      haveI : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
      let pt := levelPoint (modulus F a.index) (F.dim a.index)
        ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ
      let zs := (historyChallenges h).drop ((F.dim a.index + 1) * ℓ)
      ∃ cs : List ℕ, cs.length ≤ F.dim a.index + F.dim a.index + 1 ∧
        (∀ c ∈ cs, c < modulus F a.index) ∧
        reply h [] = encodeResidues (modulus F a.index) cs ∧
        Polynomial.ofNatCoeffList (modulus F a.index) cs =
          restrictLine
            (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
              (pt.take (F.dim a.index) ++ zs))
            (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
              (zs ++ (pt.drop (F.dim a.index)).take (F.dim a.index)))
            (table (((F.matrix a.index).map (Nat.cast : ℕ → ZMod (modulus F a.index))) ^
              2 ^ (F.steps a.index - 1 - ℓ)))) :
    acceptProb (wordVerifier F a) (Prover.ofHistoryFun reply) = 1 := by
  obtain ⟨h1, h2, hentry⟩ := ha
  have : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hsupp : ∀ z ∈ ((Prover.ofHistoryFun reply).run (wordVerifier F a) []).support,
      z.1 = true := by
    intro z hz
    simp only [wordVerifier, h1, h2, and_self, decide_true, ↓reduceIte,
      Complexity.Prover.run_map, PMF.mem_support_map_iff] at hz
    obtain ⟨⟨final, s⟩, hfin, rfl⟩ := hz
    obtain ⟨-, -, -, hok, -, hval⟩ := mem_support_run_iterate (Prover.ofHistoryFun reply) _
      (LevelInv F a (modulus F a.index)) _ _ _ (levelInv_zero F a (modulus F a.index) h1 h2 hentry)
      (fun ℓ st h hℓ hinv w hw => by
        rw [levelExec, Complexity.Prover.run_bind, PMF.mem_support_bind_iff] at hw
        obtain ⟨y, hy, hw⟩ := hw
        have hyinv := mem_support_run_iterate (Prover.ofHistoryFun reply) _
          (RoundInv F a (modulus F a.index) ℓ st) _ _ h
          (roundInv_zero F a (modulus F a.index) hℓ hinv)
          (fun k sc h' hk h'inv u hu => by
            have hspec := hsc h' ℓ k hℓ hk h'inv.1 h'inv.2.1
            have hpt' := h'inv.2.2.1
            dsimp only [startState] at hpt'
            rw [hpt', h'inv.2.2.2.1] at hspec
            exact roundInv_succ F a (modulus F a.index) reply hk h'inv _ hspec u hu) y hy
        have hlspec := hline y.2 ℓ hℓ hyinv.1 hyinv.2.1
        have hpt' := hyinv.2.2.1
        dsimp only [startState] at hpt'
        dsimp only at hlspec
        rw [hpt', hyinv.2.2.2.1] at hlspec
        exact levelInv_of_roundInv F a (modulus F a.index) reply hℓ hyinv _ hlspec w hw) _ hfin
    dsimp only at hok hval
    simp only [Prod.map, hok, Bool.true_and, decide_eq_true_eq]
    rw [← ZMod.natCast_eq_natCast_iff', F.evalBase_spec _ _ Fact.out]
    simpa [levelLang] using hval
  have hFalse : ((Prover.ofHistoryFun reply).run (wordVerifier F a) []).map Prod.fst false = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨z, hz, hfalse⟩
    rw [hsupp z hz] at hfalse
    exact Bool.noConfusion hfalse
  have hSum := (((Prover.ofHistoryFun reply).run (wordVerifier F a) []).map Prod.fst).tsum_coe
  rw [tsum_bool, hFalse, zero_add] at hSum
  exact hSum

end HistoryProver

end Cslib.Interactive.GKR.MatrixPower
