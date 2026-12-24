/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Interactive.GKR.CoreProver
import CslibFrontier.Computability.Interactive.GKR.DSPACE
import CslibFrontier.Computability.Interactive.GKR.WiringSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Doubly-efficient delegated GKR with internal AKS-verified prime selection

Assembles a self-contained doubly-efficient interactive proof for padded uniform `LayeredCircuit`
families with no external prime-modulus parameter, first parameterized over an abstract
`poly(S n, p)`-time delegated line-equation checker (`DelegatedLineProver`) and then instantiated
for log-space-uniform families via `WiringSpace` (`lineSpaceBound`) and `DSPACE`
(`exists_stateless_doublyEfficient_of_computableInSpace_polyTime`):

1. **Internal prime selection**: in one opening query, the honest prover sends
   `honestPrime C n = Cslib.bertrandPrime (4 * layerCost (C n))` (computed in `poly(S n)` time via
   `unary_bertrandPrime`). The verifier checks `4 * layerCost (C n) ≤ p ≤ 8 * layerCost (C n)` and
   `p.Prime` via `Cslib.Complexity.primes_mem_P` (AKS) in `poly(log S n)` time, rejecting otherwise,
   and then runs `verifierWithLineCheck` on `prefixInput p ++ w.map Bool.toNat`.
2. **Computable multiplexed honest prover**: `primeHistoryProver` (`Prover.ofHistoryFun` over
   `primeHistoryReply`) dispatches delegated `LineEquation` requests via
   `LineEquation.decodeRequestWord Decoder.nat` (answering endorsement requests in `O(1)` and
   same-index, same-modulus subprotocol queries with `dl.answer`), while filtering delegated
   entries from the history for `coreHistoryReply`.
3. **Padded doubly-efficient theorems**: `exists_doublyEfficientGKR_of_paddedWiring` (over an
   abstract `DelegatedLineProver`) and the intermediate padded log-space-uniform step
   `exists_doublyEfficientGKR_of_paddedLogSpaceWiring` (instantiated via a `private`
   `DSPACE`/`WiringSpace` line prover with no remaining abstract line-checker; tracking #892
   ahead of composition with `BooleanLayering` for unpadded `Circuit.IsLogspaceUniform` and
   `LogspaceUniformNCAll`) deliver for a single `PolynomiallyBounded Q`:
   verifier time `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`,
   round count `((C w.length).depth + 1) * Q ((S w.length).log2)` and per-query message
   bit-length `Q ((S w.length).log2)` against every stateful `Complexity.Prover Unit`
   (no factor linear in `w.length`; `w.length` enters through `(C w.length).depth` and
   `(S w.length).log2`, and per-query length depends on `w.length` only via `(S w.length).log2`),
   the same `((C w.length).depth + 1) * Q ((S w.length).log2)` round-count and total two-way
   transcript communication bounds on every supported honest-prover execution (with every
   verifier and prover message having bit-length at most `Q ((S w.length).log2)`),
   deterministic honest prover per-round `ComputableInOWithOutput` time `c * (pTime x + 1)` (for an
   existential constant `c`, with `pTime x ≤ P_prov (S w.length + |encReplyInput|)`) and total
   transcript work `∑ k, (pTime (w, out.2.take k, (out.2[k]).1) + 1) ≤ P_tot (S w.length)` on every
   supported execution (so actual total TM runtime across all rounds is
   `≤ c * P_tot (S w.length)`), perfect completeness
   (`acceptProb = 1`) at `honestPrime C w.length`, and soundness `≤ 1 / 3` against every
   unbounded randomized stateful `Complexity.Prover Unit` when `[1]` fails at every prime in
   `[4 * layerCost (C w.length), 8 * layerCost (C w.length)]`.
   `exists_doublyEfficientGKR_of_paddedLogSpaceWiring` assumes compact binary-index `depth`/`width`
   time and space hypotheses (`hd`, `hd_space`, `hw`, `hw_space`), layer padding `hpad`,
   unary-index wiring (`encWiringQuery ℕ encUnary encNat`), and fixed target output `[1]`, and still
   does not certify verifier work-space or public-coin transcripts.

## Main definitions

* `Cslib.Interactive.GKR.DelegatedLineProver`: abstract amplified stateless delegated line-equation
  verifier paired with a `poly(S q.index, q.modulus, |request|)`-time deterministic honest
  responder.
* `Cslib.Interactive.GKR.honestPrime`: canonical Bertrand prime in `[4 * layerCost, 8 * layerCost]`.
* `Cslib.Interactive.GKR.primeGKRVerifier`: self-contained GKR verifier with internal prime
  selection and optional `p`-dependent input prefix.
* `Cslib.Interactive.GKR.primeHistoryReply`, `Cslib.Interactive.GKR.primeHistoryProver`:
  computable deterministic history-based honest prover.

## Main results

* `Cslib.Interactive.GKR.honestPrime_spec`: primality, `[4 * layerCost, 8 * layerCost]` bounds, and
  `minModulus` lower bound for `honestPrime`.
* `Cslib.Interactive.GKR.acceptProb_primeGKRVerifier_sound`: soundness error `≤ 1 / 3` against all
  unbounded stateful randomized `Complexity.Prover Unit`.
* `Cslib.Interactive.GKR.exists_time_primeGKRVerifier`: verifier oracle-machine runtime bound
  `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`.
* `Cslib.Interactive.GKR.queryBounds_primeGKRVerifier`:
  `((C w.length).depth + 1) * poly((S w.length).log2)` round-count and
  `poly((S w.length).log2)` verifier-query-length bounds against arbitrary stateful provers (no
  factor linear in `w.length`).
* `Cslib.Interactive.GKR.acceptProb_primeGKRVerifier_primeHistoryProver`: perfect completeness
  (`= 1`) of `primeHistoryProver`.
* `Cslib.Interactive.GKR.length_primeHistoryReply_le`: history-independent
  `poly((S w.length).log2 + msg.length)` reply-length bound for `primeHistoryReply`.
* `Cslib.Interactive.GKR.exists_computableInO_primeHistoryReply`: native
  `ComputableInOWithOutput` per-round time and space certificate for `primeHistoryReply`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_paddedWiring`: intermediate
  padded-`LayeredCircuit` step (tracking #892) combining verifier time, round-count, per-message
  length, honest-prover total two-way communication, per-round and total deterministic prover time,
  perfect completeness, and soundness over an abstract `DelegatedLineProver`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_paddedLogSpaceWiring`: intermediate
  padded-`LayeredCircuit` step (tracking #892) instantiating doubly-efficient delegated GKR for
  compact log-space-uniform padded `LayeredCircuit` families via `WiringSpace` and `DSPACE`.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Abstract polynomial-time delegated line-equation checker -/

/-- An amplified stateless delegated line-equation verifier together with a deterministic honest
responder running in time and space polynomial in `S q.index`, the modulus `q.modulus`, and the
encoded request length. -/
structure DelegatedLineProver (C : ℕ → LayeredCircuit) (S : ℕ → ℕ) where
  /-- Amplified stateless oracle-PPT verifier checking a single `LineEquation ℕ`. -/
  verifier : LineEquation ℕ → FunctionOracleComp Unit Bool
  /-- Deterministic honest responder answering each subprotocol query for a `LineEquation ℕ`. -/
  answer : LineEquation ℕ → List Bool → List Bool
  /-- Unary-encoded reply-length cap for the delegated line subprotocol. -/
  limit : LineEquation ℕ → ℕ
  verifier_ppt : IsOraclePPTOn (encLineEquation ℕ encNat) encBool verifier
  limit_polyTime : ComputableInPolyTime limit (encLineEquation ℕ encNat) encUnary
  answer_length_le : ∀ q msg, (answer q msg).length ≤ limit q
  complete : ∀ q, q.Correct C →
    acceptProb (verifier q) (Complexity.Prover.stateless fun r => answer q r.2) = 1
  sound : ∀ q, ¬ q.Correct C → ∀ P : Complexity.Prover Unit,
    acceptProb (verifier q) P ≤ (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹
  answer_time : ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
    ComputableInOWithOutput (fun ⟨q, msg⟩ => answer q msg)
      (encProd (encLineEquation ℕ encNat) encBits) encBits
      (fun x => P (S x.1.index + x.1.modulus +
        (encProd (encLineEquation ℕ encNat) encBits x).length))
      (fun x => P (S x.1.index + x.1.modulus +
        (encProd (encLineEquation ℕ encNat) encBits x).length))

/-! ### Canonical Bertrand prime selection and AKS-verified opening phase -/

/-- Canonical prime modulus selected by the honest prover for circuit index `n`. -/
@[expose] def honestPrime (C : ℕ → LayeredCircuit) (n : ℕ) : ℕ :=
  Cslib.bertrandPrime (4 * layerCost (C n))

private theorem layerCost_pos (C : LayeredCircuit) : 0 < layerCost C := by
  unfold layerCost
  omega

/-- `honestPrime C n` is prime, lies in `(4 * layerCost (C n), 8 * layerCost (C n)]`, and
satisfies `minModulus (C n) ≤ honestPrime C n`. -/
theorem honestPrime_spec (C : ℕ → LayeredCircuit) (n : ℕ) :
    (honestPrime C n).Prime ∧ 4 * layerCost (C n) < honestPrime C n ∧
      honestPrime C n ≤ 8 * layerCost (C n) ∧ minModulus (C n) ≤ honestPrime C n := by
  have hpos : 4 * layerCost (C n) ≠ 0 := by
    have := layerCost_pos (C n)
    omega
  obtain ⟨hp, hgt, hle⟩ := Cslib.bertrandPrime_spec hpos
  exact ⟨hp, hgt, by change Cslib.bertrandPrime _ ≤ _; omega,
    by unfold honestPrime minModulus; omega⟩

private theorem layerCost_le_of_sizeBound (C : LayeredCircuit) {S : ℕ}
    (hd : C.depth ≤ S) (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) :
    layerCost C ≤ 5 * (S + 1) ^ 2 := by
  unfold layerCost
  have hwd : C.width C.depth ≤ S := Nat.lt_two_pow_self.le.trans (hw C.depth le_rfl)
  have hsum : ((List.range C.depth).map fun i => 5 * C.width i).sum ≤ C.depth * (5 * S) := by
    simpa using List.sum_le_length_nsmul ((List.range C.depth).map fun i => 5 * C.width i) (5 * S)
      fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hwi : C.width i ≤ S := Nat.lt_two_pow_self.le.trans (hw i (List.mem_range.mp hi).le)
        omega
  have hmul : C.depth * (5 * S) ≤ S * (5 * S) := Nat.mul_le_mul_right _ hd
  have hsq : 5 * (S + 1) ^ 2 = S * (5 * S) + 10 * S + 5 := by ring
  omega

private theorem honestPrime_le_of_sizeBound (C : ℕ → LayeredCircuit) {n S : ℕ}
    (hd : (C n).depth ≤ S) (hw : ∀ i ≤ (C n).depth, 2 ^ (C n).width i ≤ S) :
    honestPrime C n ≤ 40 * (S + 1) ^ 2 := by
  have := (honestPrime_spec C n).2.2.1
  have := layerCost_le_of_sizeBound (C n) hd hw
  omega

private theorem width_le_log2_of_pow_le {w S : ℕ} (h : 2 ^ w ≤ S) : w ≤ S.log2 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le Nat.one_lt_two h

private theorem length_encNat_le_of_le_forty_mul {p S : ℕ} (hp : p ≤ 40 * (S + 1) ^ 2) :
    (encNat p).length ≤ 11 * S.log2 + 11 := by
  have hlen := length_encNat_le_of_le_mul_pow hp
  rw [show Nat.size 40 = 6 by decide] at hlen
  omega

private theorem elemWidth_le_mul_log2_add {s p : ℕ} (hp : p ≤ 40 * (s + 1) ^ 2) :
    elemWidth p ≤ 11 * s.log2 + 12 := by
  have hlog : Nat.log 2 p ≤ (encNat p).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two] using Nat.log2_le_size p
  have hlen := length_encNat_le_of_le_forty_mul hp
  dsimp only [elemWidth]
  omega

/-- Opening phase of the prime-selecting GKR verifier: reads a candidate binary prime `p` of
bit-length at most `(8 * layerCost (C n)).size` from the prover, verifies `p.Prime` and
`4 * layerCost (C n) ≤ p ≤ 8 * layerCost (C n)`, and returns an empty-input instance with
modulus `p` if valid or `0` (causing immediate rejection) otherwise. -/
private noncomputable def primeOpenInst (C : ℕ → LayeredCircuit) (n : ℕ) :
    FunctionOracleComp Unit (Instance ℕ) := do
  let B := 4 * layerCost (C n)
  let raw ← List.take (2 * B).size <$> ProbOracleComp.query ((), encNat n)
  let p := Decoder.nat.decode raw
  if decide p.Prime && decide (B ≤ p) && decide (p ≤ 2 * B) then
    pure ⟨n, p, [], [1]⟩
  else
    pure ⟨n, 0, [], [1]⟩

/-- Self-contained GKR verifier with internal AKS-verified prime selection and optional
`p`-dependent input prefix `prefixInput p ++ w.map Bool.toNat`. -/
noncomputable def primeGKRVerifier (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool)
    (prefixInput : ℕ → List ℕ) (w : List Bool) : FunctionOracleComp Unit Bool := do
  let inst ← primeOpenInst C w.length
  verifierWithLineCheck C check
    { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }

private theorem computableInPolyTime_decide_prime_binary :
    ComputableInPolyTime (fun p : ℕ => decide p.Prime) encNat encBool := by
  obtain ⟨f, hf, hiff⟩ := Cslib.Complexity.primes_mem_P
  have hEq : f = fun p : ℕ => decide p.Prime := funext fun p => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (hiff p).symm
  exact hEq ▸ hf

private theorem isOraclePPTOn_primeOpenInst (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1) :
    IsOraclePPTOn encNat (encInstance ℕ encNat) (primeOpenInst C) := by
  open ComputableInPolyTime in
  have hB := binary_mul' (.const 4) (layerCost_pt_of_padded hd hw hpad)
  have h2B := binary_mul' (.const 2) hB
  obtain ⟨_, _, hdecDeg⟩ := Decoder.nat.computable
  have hn := fst encNat encBits
  have hp := hdecDeg.computableInPolyTime.comp (snd encNat encBits)
  exact (IsOraclePPTOn.query_take () (of_eq (f := encNat) fun _ => rfl) (binary_size.comp h2B)
    ).bind_with (IsOraclePPTOn.cond
      (bool_and' (bool_and' (computableInPolyTime_decide_prime_binary.comp hp)
        (binary_le' (hB.comp hn) hp)) (binary_le' hp (h2B.comp hn)))
      ((encInstance_mk_polyTime ℕ encNat hn hp (.const []) (.const [1])).isOraclePPTOn
        (Operation := Unit))
      ((encInstance_mk_polyTime ℕ encNat hn (.const 0) (.const []) (.const [1])).isOraclePPTOn
        (Operation := Unit)))

private theorem primeOpenInst_support (C : ℕ → LayeredCircuit) (n : ℕ)
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) (z : Instance ℕ × State)
    (hz : z ∈ (ProbOracleComp.runWith oracle (primeOpenInst C n) s).support) :
    z.1.index = n ∧ z.1.input = [] ∧ z.1.claimedOutput = [1] ∧
      z.1.modulus ≤ 8 * layerCost (C n) ∧
      (z.1.modulus = 0 ∨
        (z.1.modulus.Prime ∧ 4 * layerCost (C n) ≤ z.1.modulus ∧
          z.1.modulus ≤ 8 * layerCost (C n))) := by
  simp only [primeOpenInst, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  rcases hz with ⟨⟨raw, s'⟩, ⟨⟨w, _⟩, _, hraw⟩, hz⟩
  split_ifs at hz with hcond
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨rfl, rfl, rfl, by dsimp only; omega,
      Or.inr ⟨hcond.1.1, hcond.1.2, by dsimp only; omega⟩⟩
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl, Nat.zero_le _, Or.inl rfl⟩

/-- **Soundness of `primeGKRVerifier`**: if no prime `p ∈ [4 * layerCost, 8 * layerCost]` makes the
prefixed input evaluate to `[1]`, and `check` has soundness error `≤ (100 * max 1 depth)⁻¹` on
incorrect line equations, then every unbounded stateful randomized `Complexity.Prover Unit` is
accepted with probability at most `1 / 3`. -/
theorem acceptProb_primeGKRVerifier_sound (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool)
    (hcheck : ∀ q : LineEquation ℕ, ¬ q.Correct C → ∀ P : Complexity.Prover Unit,
      acceptProb (check q) P ≤ (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹)
    (prefixInput : ℕ → List ℕ) (w : List Bool)
    (hfalse : ∀ p : ℕ, p.Prime → 4 * layerCost (C w.length) ≤ p → p ≤ 8 * layerCost (C w.length) →
      ¬ (⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩ : Instance ℕ).CorrectOutputFor C)
    (P : Complexity.Prover Unit) :
    acceptProb (primeGKRVerifier C check prefixInput w) P ≤ 1 / 3 := by
  rw [acceptProb, primeGKRVerifier, Complexity.Prover.run_bind, PMF.map_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_support _ fun ⟨inst, s'⟩ hsupp => ?_
  obtain ⟨hidx, _, hclaim, _, hmod⟩ :=
    primeOpenInst_support C w.length P.respond P.init (inst, s') hsupp
  dsimp only at hidx hclaim hmod
  rcases hmod with hzero | ⟨hp, hlo, hhi⟩
  · have hlt : ({ inst with input := prefixInput inst.modulus ++ w.map Bool.toNat } :
        Instance ℕ).modulus < minModulus (C inst.index) := by
      have := layerCost_pos (C inst.index)
      dsimp only [minModulus]
      omega
    rw [verifierWithLineCheck_of_lt_minModulus C check hlt]
    simp only [Complexity.Prover.run_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]
  · let inst' : Instance ℕ := { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }
    have hnot : ¬ inst'.CorrectOutputFor C := by
      cases inst
      dsimp only at hidx hclaim
      subst hidx hclaim
      exact hfalse _ hp hlo hhi
    have hsound : (PMF.map Prod.fst (ProbOracleComp.runWith P.respond
        (verifierWithLineCheck C check inst') s')) true ≤
        (layerCost (C inst'.index) : ℝ≥0∞) / inst'.modulus + 1 / 100 := by
      simpa only [acceptProb, Complexity.Prover.run_eq_runWith] using
        acceptProb_verifierWithLineCheck_sound C check hcheck inst' hp hnot { P with init := s' }
    have h14 : (layerCost (C inst'.index) : ℝ≥0∞) / inst'.modulus ≤ 1 / 4 := by
      refine ENNReal.div_le_of_le_mul ?_
      have hmul : (4 : ℝ≥0∞) * layerCost (C inst'.index) ≤ inst'.modulus := by
        exact_mod_cast (hidx.symm ▸ hlo : 4 * layerCost (C inst'.index) ≤ inst'.modulus)
      calc (layerCost (C inst'.index) : ℝ≥0∞)
          = (1 / 4 : ℝ≥0∞) * (4 * layerCost (C inst'.index)) := by
            rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ (1 / 4 : ℝ≥0∞) * inst'.modulus := by gcongr
    have hsum : (1 : ℝ≥0∞) / 4 + 1 / 100 ≤ 1 / 3 := by
      have h' := ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) / 4 + 1 / 100 ≤ 1 / 3)
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)] at h'
      simpa using h'
    exact hsound.trans ((add_le_add h14 le_rfl).trans hsum)

/-- **Verifier time bound for `primeGKRVerifier`**: runs on a single halting probabilistic oracle
machine in `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)` steps. -/
theorem exists_time_primeGKRVerifier (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) :
    ∃ (time : List Bool → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool time (primeGKRVerifier C check prefixInput) ∧
      Cslib.PolynomiallyBounded Q ∧
      ∀ w : List Bool,
        time w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2 :=
  exists_time_prefixedVerifier_of_padded C hd hw hpad hc hpref
    (isOraclePPTOn_primeOpenInst C hd hw hpad)
    (fun n _ oracle s z hz => (primeOpenInst_support C n oracle s z hz).1)
    S hn

private theorem primeOpenInst_queryBounds (C : ℕ → LayeredCircuit) {S : ℕ → ℕ}
    (hn : ∀ n, n ≤ S n) (n : ℕ) :
    (primeOpenInst C n).IsQueryBounded 1 ∧
      (primeOpenInst C n).QueriesSatisfy (fun req => req.2.length ≤ (S n).log2 + 1) ∧
      ∀ inst ∈ OracleComp.support (primeOpenInst C n),
        inst.index = n ∧ inst.modulus ≤ 8 * layerCost (C n) := by
  refine ⟨ProbOracleComp.isCostBounded_query_map_bind (n := 0) fun _ => by
      dsimp only
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0,
    OracleComp.QueriesSatisfy.bind ((OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.QueriesSatisfy.query (length_encNat_le_log2 (hn n)))) fun _ => by
      dsimp only
      split_ifs <;> exact OracleComp.QueriesSatisfy.pure _, fun inst hmem => ?_⟩
  simp only [primeOpenInst, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_query, ProbOracleComp.query,
    Set.mem_univ, true_and] at hmem
  rcases hmem with ⟨raw, -, hmem⟩
  split_ifs at hmem with hcond
  · rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, by dsimp only; omega⟩
  · rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨rfl, Nat.zero_le _⟩

private theorem length_encLineEquation_le_of_sizeBound {C : ℕ → LayeredCircuit}
    {q : LineEquation ℕ} {n S : ℕ}
    (hn : n ≤ S) (hd : (C n).depth ≤ S) (hw : ∀ i ≤ (C n).depth, 2 ^ (C n).width i ≤ S)
    (hidx : q.index = n) (hlay : q.layer < (C n).depth) (hmod : q.modulus ≤ 40 * (S + 1) ^ 2)
    (hpt : q.point.length = (C n).width (q.layer + 1))
    (hlf : q.left.length ≤ (C n).width q.layer)
    (hrt : q.right.length ≤ (C n).width q.layer)
    (hqv : ∀ v ∈ q.point, v < q.modulus) (hqlv : ∀ v ∈ q.left, v < q.modulus)
    (hqrv : ∀ v ∈ q.right, v < q.modulus)
    (hcl : q.claim < q.modulus) (hz : q.atZero < q.modulus) (ho : q.atOne < q.modulus) :
    (encLineEquation ℕ encNat q).length ≤ 5000 * (S.log2 + 1) ^ 2 := by
  set L := S.log2
  set M := L * (22 * L + 23) + 11 * L + 11
  have hm : (encNat q.modulus).length ≤ 11 * L + 11 :=
    length_encNat_le_of_le_forty_mul hmod
  have hsc {v : ℕ} (hv : v < q.modulus) : (encNat v).length ≤ M :=
    ((length_encNat_mono hv.le).trans hm).trans (by dsimp only [M]; omega)
  have hi : (encNat q.index).length ≤ M :=
    (length_encNat_le_log2 (hidx ▸ hn)).trans (by dsimp only [M]; omega)
  have hla : (encNat q.layer).length ≤ M :=
    (length_encNat_le_log2 (hlay.le.trans hd)).trans (by dsimp only [M]; omega)
  have hvec {xs : List ℕ} (hxs : xs.length ≤ L) (hxm : ∀ v ∈ xs, v < q.modulus) :
      (encNatList xs).length ≤ M := by
    have h1 := length_encList_le_mul encNat hxs fun v hv =>
      (length_encNat_mono (hxm v hv).le).trans hm
    have h2 : 2 * (11 * L + 11) + 1 = 22 * L + 23 := by omega
    rw [h2] at h1
    dsimp only [M, encNatList] at h1 ⊢
    omega
  have hp := hvec (hpt ▸ width_le_log2_of_pow_le (hw _ (by omega))) hqv
  have hl := hvec (hlf.trans (width_le_log2_of_pow_le (hw _ hlay.le))) hqlv
  have hr := hvec (hrt.trans (width_le_log2_of_pow_le (hw _ hlay.le))) hqrv
  have hclm := hsc hcl
  have hzm := hsc hz
  have hom := hsc ho
  have hbound : (encLineEquation ℕ encNat q).length ≤ 17 * M + 8 := by
    simp only [encLineEquation_apply, encLineEquationFields, length_encProd]
    omega
  have hM : 17 * M + 8 ≤ 5000 * (L + 1) ^ 2 := by
    have hsq : 5000 * (L + 1) ^ 2 = 5000 * (L * L) + 10000 * L + 5000 := by ring
    have hM' : 17 * M + 8 = 374 * (L * L) + 578 * L + 195 := by dsimp only [M]; ring
    omega
  exact hbound.trans hM

private theorem queryBounds_verifierWithLineCheck_of_sizeBound (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool) {c d n S : ℕ}
    (hq : ∀ q : LineEquation ℕ,
      (check q).IsQueryBounded (c * ((encLineEquation ℕ encNat q).length + 1) ^ d) ∧
        (check q).QueriesSatisfy fun r =>
          r.2.length ≤ c * ((encLineEquation ℕ encNat q).length + 1) ^ d)
    (inst : Instance ℕ) (hidx : inst.index = n) (hn : n ≤ S) (hd : (C n).depth ≤ S)
    (hw : ∀ i ≤ (C n).depth, 2 ^ (C n).width i ≤ S)
    (hmod : inst.modulus ≤ 40 * (S + 1) ^ 2) (Q₀ : ℕ)
    (hQ₀ : c * (5000 * (S.log2 + 1) ^ 2 + 1) ^ d ≤ Q₀) :
    (verifierWithLineCheck C check inst).IsQueryBounded
      (1 + (C n).depth * (4 * S.log2 + 2 + Q₀)) ∧
    (verifierWithLineCheck C check inst).QueriesSatisfy fun req =>
      req.2.length ≤ max Q₀ ((S.log2 + 1) * (22 * S.log2 + 23)) := by
  rcases inst with ⟨idx, mod, inp, clm⟩
  dsimp only at hidx hmod ⊢
  subst hidx
  have hqb := queryBounds_verifierWithLineCheck C check ⟨idx, mod, inp, clm⟩ Q₀ Q₀
    fun q hqidx hqlay hqmod hqpt hql hqr hqv hqlv hqrv hqcl hqz hqo =>
      have hlen := length_encLineEquation_le_of_sizeBound hn hd hw hqidx hqlay (hqmod ▸ hmod)
        hqpt hql hqr (hqmod ▸ hqv) (hqmod ▸ hqlv) (hqmod ▸ hqrv)
        (hqmod ▸ hqcl) (hqmod ▸ hqz) (hqmod ▸ hqo)
      have hle := hQ₀.trans' (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
      ⟨(hq q).1.mono hle, (hq q).2.mono fun _ hr => hr.trans hle⟩
  have hsum := Finset.sum_le_card_nsmul (Finset.range (C idx).depth)
    (fun i => 4 * (C idx).width i + 2 + Q₀) (4 * S.log2 + 2 + Q₀) fun i hi => by
      have hwi := width_le_log2_of_pow_le (hw i (Finset.mem_range.mp hi).le)
      omega
  simp only [Finset.card_range, smul_eq_mul] at hsum
  have hmod_len := length_encNat_le_of_le_forty_mul hmod
  have hwd := width_le_log2_of_pow_le (hw (C idx).depth le_rfl)
  refine ⟨hqb.1.mono (Nat.add_le_add_left hsum 1), hqb.2.mono fun _ h => ?_⟩
  rcases le_max_iff.mp h with h | h
  · exact h.trans (le_max_left _ _)
  · have hmul := Nat.mul_le_mul (show max 1 ((C idx).width (C idx).depth) ≤ S.log2 + 1 by omega)
      (show 2 * (encNat mod).length + 1 ≤ 22 * S.log2 + 23 by omega)
    exact h.trans (hmul.trans (le_max_right _ _))

/-- Round-count and verifier-query-length budgets for `primeGKRVerifier` against arbitrary
stateful provers: the verifier makes at most `((C w.length).depth + 1) * Q ((S w.length).log2)`
queries, each of bit-length at most `Q ((S w.length).log2)`, with no factor linear in `w.length`
(`w.length` enters only through `(C w.length).depth` and `(S w.length).log2`). -/
theorem queryBounds_primeGKRVerifier (C : ℕ → LayeredCircuit)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    (prefixInput : ℕ → List ℕ) (S : ℕ → ℕ)
    (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧ Monotone Q ∧
      (∀ w : List Bool,
        (primeGKRVerifier C check prefixInput w).IsQueryBounded
          (((C w.length).depth + 1) * Q (S w.length).log2)) ∧
      ∀ w : List Bool,
        (primeGKRVerifier C check prefixInput w).QueriesSatisfy fun req =>
          req.2.length ≤ Q (S w.length).log2 := by
  obtain ⟨c, d, hq⟩ := hc.query_bounds
  let Q₀ (L : ℕ) : ℕ := c * (5000 * (L + 1) ^ 2 + 1) ^ d
  let Q (L : ℕ) : ℕ := 4 * L + 2 + Q₀ L + (L + 1) * (22 * L + 23) + L + 4
  have hstep (w : List Bool) (inst : Instance ℕ)
      (hi : inst ∈ OracleComp.support (primeOpenInst C w.length)) :=
    have h := (primeOpenInst_queryBounds C hn w.length).2.2 inst hi
    have hmod_b : inst.modulus ≤ 40 * (S w.length + 1) ^ 2 := by
      have := layerCost_le_of_sizeBound (C w.length) (hdepth w.length) (hwidth w.length)
      omega
    queryBounds_verifierWithLineCheck_of_sizeBound C check hq
      { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }
      h.1 (hn w.length) (hdepth w.length) (hwidth w.length) hmod_b (Q₀ (S w.length).log2) le_rfl
  have hpb : Cslib.PolynomiallyBounded Q := by
    dsimp only [Q, Q₀]
    fun_prop
  have hmono : Monotone Q := fun _ _ h => by
    dsimp only [Q, Q₀]
    gcongr
  refine ⟨Q, hpb, hmono, fun w => ?_, fun w => ?_⟩
  · refine (OracleComp.IsCostBounded.bind_on_support (primeOpenInst_queryBounds C hn w.length).1
      fun inst hi => (hstep w inst hi).1).mono ?_
    have hq1 := Nat.mul_le_mul_left (C w.length).depth
      (show 4 * (S w.length).log2 + 2 + Q₀ (S w.length).log2 ≤ Q (S w.length).log2 from
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [Q] at hq1 ⊢
    omega
  · refine OracleComp.IsCostBounded.bind_on_support (m := 0)
      ((primeOpenInst_queryBounds C hn w.length).2.1.mono fun _ h => by
        dsimp only [Q]
        omega)
      fun inst hi => (hstep w inst hi).2.mono fun _ h => by
        dsimp only [Q]
        omega

/-! ### Computable multiplexed honest prover and perfect completeness -/

/-- Filter delegated `LineEquation` entries out of an interaction history, leaving only the core
GKR messages consumed by `coreHistoryReply`. -/
private def filterCoreHistory (h : Interaction.History) : Interaction.History :=
  h.filter fun e => (LineEquation.decodeRequestWord Decoder.nat e.1).isNone

/-- History-based deterministic reply for `verifierWithLineCheck` with delegated line checks. -/
private def multiplexedHistoryReply (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (inst : Instance ℕ)
    (h : Interaction.History) (msg : List Bool) : List Bool :=
  match LineEquation.decodeRequestWord Decoder.nat msg with
  | some (_, none) => [true]
  | some (q, some subMsg) =>
    if q.index = inst.index ∧ q.modulus = inst.modulus then dl.answer q subMsg else []
  | none => coreHistoryReply C wiring inst (filterCoreHistory h) msg

/-- History-based deterministic reply for `primeGKRVerifier`: sends `encNat (honestPrime C |w|)` on
the empty history and delegates subsequent messages on `h.tail` across `LineEquation` requests and
`coreHistoryReply`. -/
def primeHistoryReply (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ)
    (w : List Bool) (h : Interaction.History) (msg : List Bool) : List Bool :=
  match h with
  | [] => encNat (honestPrime C w.length)
  | _ :: rest =>
    let p := honestPrime C w.length
    multiplexedHistoryReply C wiring dl
      ⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩ rest msg

/-- Explicit deterministic `Complexity.Prover.ofHistoryFun` honest prover for
`primeGKRVerifier`. -/
noncomputable abbrev primeHistoryProver (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ)
    (w : List Bool) : Complexity.Prover Unit :=
  Complexity.Prover.ofHistoryFun (primeHistoryReply C wiring dl prefixInput w)

private theorem acceptProb_verifierWithLineCheck_multiplexedHistoryProver
    (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ}
    (dl : DelegatedLineProver C S) (inst : Instance ℕ) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus) (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb
      (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst)
      (Complexity.Prover.ofHistoryFun (multiplexedHistoryReply C wiring dl inst)) = 1 := by
  let isCore (msg : List Bool) : Bool := (LineEquation.decodeRequestWord Decoder.nat msg).isNone
  let delReply (msg : List Bool) : List Bool :=
    match LineEquation.decodeRequestWord Decoder.nat msg with
    | some (_, none) => [true]
    | some (q, some subMsg) =>
      if q.index = inst.index ∧ q.modulus = inst.modulus then dl.answer q subMsg else []
    | none => []
  have hreply : multiplexedHistoryReply C wiring dl inst = fun h msg =>
      if isCore msg then coreHistoryReply C wiring inst (h.filter fun e => isCore e.1) msg
      else delReply msg := by
    funext h msg
    dsimp only [multiplexedHistoryReply, filterCoreHistory, isCore, delReply]
    split <;> simp_all
  rw [hreply]
  refine acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck C wiring
    (LineEquation.withMessages encNat dl.verifier dl.limit) isCore delReply inst hp hmin hcorr hw
    (fun w hord => by
      have hnone : LineEquation.decodeRequestWord Decoder.nat w = none := by
        rcases hord with ⟨n, rfl⟩ | ⟨ns, rfl⟩ | rfl
        · exact LineEquation.decodeRequestWord_encNat Decoder.nat n
        · exact LineEquation.decodeRequestWord_encNatList Decoder.nat ns
        · exact LineEquation.decodeRequestWord_encNatList Decoder.nat []
      simp [isCore, hnone])
    fun q hidx hmod hq State r hr s =>
      LineEquation.runWith_withMessages_of_respond encNat dl.verifier dl.answer dl.limit r q s
        (dl.answer_length_le q) (dl.complete q hq)
        (by
          have h1 := hr (LineEquation.requestWord encNat q none) s
            (by simp [isCore, LineEquation.decodeRequestWord_requestWord])
          simpa [delReply, LineEquation.decodeRequestWord_requestWord] using h1)
        (fun m s' => by
          have h1 := hr (LineEquation.requestWord encNat q (some m)) s'
            (by simp [isCore, LineEquation.decodeRequestWord_requestWord])
          simpa [delReply, LineEquation.decodeRequestWord_requestWord, hidx, hmod] using h1)

/-- **Perfect completeness of `primeHistoryProver`**: on every Boolean input `w` whose circuit
instance with modulus `honestPrime C w.length` evaluates to `[1]`, `primeHistoryProver` is accepted
with probability `1`. -/
theorem acceptProb_primeGKRVerifier_primeHistoryProver
    (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ}
    (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ) (w : List Bool)
    (hcorr : (⟨w.length, honestPrime C w.length,
        prefixInput (honestPrime C w.length) ++ w.map Bool.toNat,
        [1]⟩ : Instance ℕ).CorrectOutputFor C)
    (hw : ∀ g r, r < (C w.length).depth →
      ∀ (a : Fin ((C w.length).width (r + 1)) → Bool) (b c : Fin ((C w.length).width r) → Bool),
        wiring ⟨w.length, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C w.length).isWiring g r a b c) :
    acceptProb
      (primeGKRVerifier C (LineEquation.withMessages encNat dl.verifier dl.limit) prefixInput w)
      (primeHistoryProver C wiring dl prefixInput w) = 1 := by
  set p := honestPrime C w.length
  obtain ⟨hp, hlo, hhi, hmin⟩ := honestPrime_spec C w.length
  have hlen : (encNat p).length ≤ (2 * (4 * layerCost (C w.length))).size := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (by omega)
  have hopen : ProbOracleComp.runWith (primeHistoryProver C wiring dl prefixInput w).respond
      (primeOpenInst C w.length) [] =
      PMF.pure (⟨w.length, p, [], [1]⟩, [(encNat w.length, encNat p)]) := by
    have hdec : Decoder.nat.decode
        (List.take (2 * (4 * layerCost (C w.length))).size (encNat p)) = p := by
      rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]
    simp only [primeOpenInst, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, primeHistoryProver, Complexity.Prover.ofHistoryFun,
      primeHistoryReply, PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, List.nil_append]
    dsimp only [p, encNat_apply] at hdec ⊢
    split_ifs with hcond
    · simp only [ProbOracleComp.runWith_pure, hdec]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hdec] at hcond
      exact absurd ⟨⟨hp, hlo.le⟩, by omega⟩ hcond
  let inst : Instance ℕ := ⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩
  have hbisim : (ProbOracleComp.runWith (primeHistoryProver C wiring dl prefixInput w).respond
      (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst)
      [(encNat w.length, encNat p)]).map Prod.fst true =
      (ProbOracleComp.runWith
        (Complexity.Prover.ofHistoryFun (multiplexedHistoryReply C wiring dl inst)).respond
        (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst)
        []).map Prod.fst true := by
    have hmap := ProbOracleComp.runWith_map_state
      (Complexity.Prover.ofHistoryFun (multiplexedHistoryReply C wiring dl inst)).respond
      (primeHistoryProver C wiring dl prefixInput w).respond
      (fun h => (encNat w.length, encNat p) :: h)
      (fun q h => by
        simp [primeHistoryProver, Complexity.Prover.ofHistoryFun, primeHistoryReply, inst, p])
      (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst) []
    simpa only [PMF.map_comp, Function.comp_def] using
      (congrArg (fun μ : PMF (Bool × Interaction.History) => (μ.map Prod.fst) true) hmap).symm
  rw [acceptProb, primeGKRVerifier, Complexity.Prover.run_bind, Complexity.Prover.run_eq_runWith]
  change ((ProbOracleComp.runWith (primeHistoryProver C wiring dl prefixInput w).respond
    (primeOpenInst C w.length) []).bind _).map Prod.fst true = 1
  rw [hopen, PMF.pure_bind]
  exact hbisim.trans (acceptProb_verifierWithLineCheck_multiplexedHistoryProver C wiring dl inst
    hp hmin hcorr hw)

/-! ### Native `ComputableInOWithOutput` runtime certificates (per-round and total execution) -/

private theorem computableInPolyTime_filterCoreHistory :
    ComputableInPolyTime filterCoreHistory
      (encList (encProd encBits encBits)) (encList (encProd encBits encBits)) :=
  ComputableInPolyTime.filter <| ComputableInPolyTime.optionIsNone <|
    (LineEquation.computableInPolyTime_decodeRequestWord Decoder.nat).comp
      (ComputableInPolyTime.fst encBits encBits)

private theorem replyInput_decodeMsg_polyTime :
    ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) =>
        LineEquation.decodeRequestWord Decoder.nat x.2.2)
      (Interaction.encReplyInput encBits) (LineEquation.encDecodedRequest ℕ encNat) :=
  (LineEquation.computableInPolyTime_decodeRequestWord Decoder.nat).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

private theorem replyInput_len_polyTime :
    ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) => x.1.length)
      (Interaction.encReplyInput encBits) encNat :=
  (ComputableInOWithOutput.lengthNat.computableInPolyTime .self .self).comp
    (ComputableInPolyTime.fst _ _)

private theorem length_encProd_honestPrime_le {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (x : List Bool × (Interaction.History × List Bool)) :
    (encProd (Interaction.encReplyInput encBits) encNat (x, honestPrime C x.1.length)).length + 1 ≤
      42 * (S x.1.length + (Interaction.encReplyInput encBits x).length + 1) ^ 2 := by
  have hp := (length_encNat_le_self (honestPrime C x.1.length)).trans
    (honestPrime_le_of_sizeBound C (hdepth x.1.length) (hwidth x.1.length))
  have hpair :
      (encProd (Interaction.encReplyInput encBits) encNat (x, honestPrime C x.1.length)).length =
        2 * (Interaction.encReplyInput encBits x).length + 1 +
          (encNat (honestPrime C x.1.length)).length :=
    length_encProd _ _ _
  set s := S x.1.length
  set l := (Interaction.encReplyInput encBits x).length
  have hsq : (s + 1) ^ 2 ≤ (s + l + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hl : s + l + 1 ≤ (s + l + 1) ^ 2 := Nat.le_self_pow (by omega) _
  omega

private theorem exists_computableInO_honestPrime_replyInput (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    (S : ℕ → ℕ) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    let encIn := Interaction.encReplyInput encBits
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun x : List Bool × (Interaction.History × List Bool) => honestPrime C x.1.length)
        encIn encNat
        (fun x => P (S x.1.length + (encIn x).length))
        (fun x => P (S x.1.length + (encIn x).length)) := by
  intro encIn
  have hB_pt := ComputableInPolyTime.binary_mul' (.const 4) (layerCost_pt_of_padded hd hw hpad)
  have hber_pt : ComputableInPolyTime Cslib.bertrandPrime encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_bertrandPrime ComputableInPolyTime.id')
  obtain ⟨dB, _, hBDeg⟩ := hB_pt.exists_degree
  obtain ⟨dP, _, hPDeg⟩ := hber_pt.exists_degree
  have hcomp := (hPDeg.inO.comp (ComputableInOWithOutput.natToUnary.comp hBDeg.inO)).comp
    (ComputableInOWithOutput.lengthNat.comp_linear
      (ComputableInOWithOutput.fst encBits
        (encProd (encList (encProd encBits encBits)) encBits)))
  let P (m : ℕ) := m + (m + 1) ^ dB + 20 * (m + 1) ^ 2 + (20 * (m + 1) ^ 2 + 1) ^ dP
  refine ⟨P, by dsimp only [P]; fun_prop, fun _ _ h => by dsimp only [P]; gcongr,
    hcomp.mono_le (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set m := S x.1.length + (encIn x).length
    have hxl : x.1.length ≤ (encIn x).length :=
      length_le_encProd_left encBits _ x
    have hwx : (encNat x.1.length).length ≤ m := (length_encNat_le_self _).trans (by omega)
    have h4lc : 4 * layerCost (C x.1.length) ≤ 20 * (m + 1) ^ 2 := by
      have h1 := layerCost_le_of_sizeBound (C x.1.length) (hdepth x.1.length) (hwidth x.1.length)
      have h2 : (S x.1.length + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdB := Nat.pow_le_pow_left (Nat.add_le_add_right hwx 1) dB
    have hdP := Nat.pow_le_pow_left (Nat.add_le_add_right h4lc 1) dP
    dsimp only [Function.comp_apply, encIn, Interaction.encReplyInput, P, m] at h4lc hdB hdP ⊢
    simp only [encUnary_apply, List.length_replicate]
    omega

private def delegatedNormReq (x : List Bool × (Interaction.History × List Bool)) :
    LineEquation ℕ × List Bool :=
  (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim
    (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, [])
    fun p => p.2.elim (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, [])
      fun subMsg => ({ p.1 with index := x.1.length }, subMsg)

private theorem delegatedNormReq_polyTime :
    ComputableInPolyTime delegatedNormReq (Interaction.encReplyInput encBits)
      (encProd (encLineEquation ℕ encNat) encBits) := by
  open ComputableInPolyTime in
  let encIn := Interaction.encReplyInput encBits
  let encP := encProd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hdef : ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
      (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, ([] : List Bool)))
      encIn (encProd (encLineEquation ℕ encNat) encBits) :=
    (encLineEquation_mk_polyTime ℕ encNat replyInput_len_polyTime
      (.const 0) (.const 0) (.const []) (.const []) (.const []) (.const 0) (.const 0)
      (.const 0)).prod (.const [])
  have hp1 := fst encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp2 := snd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hq0 := (fst (encLineEquation ℕ encNat) (encSilentOption encBits)).comp hp2
  have hq' : ComputableInPolyTime (fun p : (List Bool × (Interaction.History × List Bool)) ×
        (LineEquation ℕ × Option (List Bool)) => { p.2.1 with index := p.1.1.length })
      encP (encLineEquation ℕ encNat) :=
    encLineEquation_mk_polyTime ℕ encNat (replyInput_len_polyTime.comp hp1)
      (encLineEquation_layer_polyTime ℕ encNat hq0) (encLineEquation_modulus_polyTime ℕ encNat hq0)
      (encLineEquation_point_polyTime ℕ encNat hq0) (encLineEquation_left_polyTime ℕ encNat hq0)
      (encLineEquation_right_polyTime ℕ encNat hq0) (encLineEquation_claim_polyTime ℕ encNat hq0)
      (encLineEquation_atZero_polyTime ℕ encNat hq0) (encLineEquation_atOne_polyTime ℕ encNat hq0)
  exact optionElimWithInput replyInput_decodeMsg_polyTime hdef <|
    optionElimWithInput
      ((snd (encLineEquation ℕ encNat) (encSilentOption encBits)).comp hp2)
      (hdef.comp hp1)
      ((hq'.comp (fst encP encBits)).prod (snd encP encBits))

private theorem delegatedFlags_polyTime :
    let encIn := Interaction.encReplyInput encBits
    ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim false
          fun p => p.2.isNone) encIn encBool ∧
    ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim false
          fun p => p.2.elim false fun _ => decide (p.1.index = x.1.length)) encIn encBool := by
  intro encIn
  let encP := encProd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp2 := ComputableInPolyTime.snd encIn (LineEquation.encRequestPayload ℕ encNat)
  have ho := (ComputableInPolyTime.snd (encLineEquation ℕ encNat)
    (encSilentOption encBits)).comp hp2
  have heq : ComputableInPolyTime (fun p : (List Bool × (Interaction.History × List Bool)) ×
        (LineEquation ℕ × Option (List Bool)) => decide (p.2.1.index = p.1.1.length))
      encP encBool :=
    ComputableInPolyTime.decide_eq'
      (encLineEquation_index_polyTime ℕ encNat
        ((ComputableInPolyTime.fst (encLineEquation ℕ encNat) (encSilentOption encBits)).comp hp2))
      (replyInput_len_polyTime.comp
        (ComputableInPolyTime.fst encIn (LineEquation.encRequestPayload ℕ encNat)))
  exact ⟨.optionElimWithInput replyInput_decodeMsg_polyTime (.const false) (.optionIsNone ho),
    .optionElimWithInput replyInput_decodeMsg_polyTime (.const false)
      (.optionElimWithInput ho (.const false) (heq.comp (.fst encP encBits)))⟩

private theorem exists_computableInO_delegatedBranch (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {S : ℕ → ℕ} (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (dl : DelegatedLineProver C S) :
    let encIn := Interaction.encReplyInput encBits
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun x : List Bool × (Interaction.History × List Bool) =>
          match LineEquation.decodeRequestWord Decoder.nat x.2.2 with
          | some (_, none) => [true]
          | some (q, some subMsg) =>
            if q.index = x.1.length ∧ q.modulus = honestPrime C x.1.length then
              dl.answer q subMsg
            else []
          | none => [])
        encIn encBits
        (fun x => P (S x.1.length + (encIn x).length))
        (fun x => P (S x.1.length + (encIn x).length)) := by
  intro encIn
  obtain ⟨Ph, hPh, hmPh, hprimeX⟩ :=
    exists_computableInO_honestPrime_replyInput C hd hw hpad S hdepth hwidth
  obtain ⟨Pd, hPd, hmPd, hans⟩ := dl.answer_time
  obtain ⟨dn, _, hndeg⟩ := delegatedNormReq_polyTime.exists_degree
  obtain ⟨cn, dnl, hnl⟩ := delegatedNormReq_polyTime.polyBounded_length.exists_le
  obtain ⟨de, _, hedeg⟩ := delegatedFlags_polyTime.1.exists_degree
  obtain ⟨ds, _, hsdeg⟩ := delegatedFlags_polyTime.2.exists_degree
  have hmodPt : ComputableInPolyTime (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
      decide ((delegatedNormReq u.1).1.modulus = u.2)) (encProd encIn encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      (encLineEquation_modulus_polyTime ℕ encNat
        ((ComputableInPolyTime.fst (encLineEquation ℕ encNat) encBits).comp
          (delegatedNormReq_polyTime.comp (ComputableInPolyTime.fst encIn encNat))))
      (ComputableInPolyTime.snd encIn encNat)
  obtain ⟨dm, _, hmdeg⟩ := hmodPt.exists_degree
  have hmodChk := hmdeg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod hprimeX)
  have hbr := hedeg.inO.ite (.const [true])
    (hsdeg.inO.ite (hmodChk.ite (hans.comp hndeg.inO) (.const [])) (.const []))
  let P (m : ℕ) := (m + 1) ^ de + (m + 1) ^ ds + Ph m + (42 * (m + 1) ^ 2) ^ dm +
    (m + 1) ^ dn + 2 * m + Pd (m + 40 * (m + 1) ^ 2 + cn * (m + 1) ^ dnl) + 4
  have hPpoly : Cslib.PolynomiallyBounded P := by
    dsimp only [P]
    fun_prop
  have hPmono : Monotone P := fun _ _ h => by
    dsimp only [P]
    have := hmPh h
    gcongr
    exact hmPd (by gcongr)
  refine ⟨P, hPpoly, hPmono,
    (hbr.of_enc_eq fun x => congrArg encBits ?_).mono_le (fun x => ?_) (fun x => ?_)⟩
  · dsimp only [Function.comp_apply]
    rcases h : LineEquation.decodeRequestWord Decoder.nat x.2.2 with _ | ⟨q, _ | subMsg⟩
    · simp
    · simp
    · by_cases hi : q.index = x.1.length
      · cases q
        dsimp only at hi
        subst hi
        simp [delegatedNormReq, h]
      · simp [hi]
  all_goals
    set m := S x.1.length + (encIn x).length
    have hL : (encIn x).length + 1 ≤ m + 1 := by omega
    have hde := Nat.pow_le_pow_left hL de
    have hds := Nat.pow_le_pow_left hL ds
    have hdn := Nat.pow_le_pow_left hL dn
    have hdm := Nat.pow_le_pow_left (length_encProd_honestPrime_le hdepth hwidth x) dm
    dsimp only [Function.comp_apply, encIn, P, m] at hde hds hdn hdm ⊢
    split_ifs with _ _ hmod
    · omega
    · have hidx : (delegatedNormReq x).1.index = x.1.length := by
        rcases h : LineEquation.decodeRequestWord Decoder.nat x.2.2 with _ | ⟨_, _ | _⟩ <;>
          simp [delegatedNormReq, h]
      have hp_le := (honestPrime_le_of_sizeBound C (hdepth x.1.length) (hwidth x.1.length)).trans
        (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega : S x.1.length + 1 ≤ m + 1) 2))
      have hnl' := (hnl x).trans (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left hL dnl))
      have h2 := hmPd (show S (delegatedNormReq x).1.index + (delegatedNormReq x).1.modulus +
          (encProd (encLineEquation ℕ encNat) encBits (delegatedNormReq x)).length ≤
          m + 40 * (m + 1) ^ 2 + cn * (m + 1) ^ dnl by
        rw [hidx, decide_eq_true_eq.mp hmod]
        omega)
      dsimp only [m, encIn] at h2
      omega
    · omega
    · omega

private theorem coreBranchArg_polyTime {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList) :
    ComputableInPolyTime
      (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
        (⟨u.1.1.length, u.2, prefixInput u.2 ++ u.1.1.map Bool.toNat, [1]⟩,
          (filterCoreHistory u.1.2.1.tail, u.1.2.2)))
      (encProd (Interaction.encReplyInput encBits) encNat)
      (Interaction.encReplyInput (encInstance ℕ encNat)) := by
  let encIn := Interaction.encReplyInput encBits
  have hu1 := ComputableInPolyTime.fst encIn encNat
  have hp := ComputableInPolyTime.snd encIn encNat
  have hidx := replyInput_len_polyTime.comp hu1
  have hmap := (ComputableInOWithOutput.bitsToNats.computableInPolyTime .self .self).comp
    ((ComputableInPolyTime.fst _ _).comp hu1)
  have hpf := hpref.comp hp
  have hinst : ComputableInPolyTime
      (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
        (⟨u.1.1.length, u.2, prefixInput u.2 ++ u.1.1.map Bool.toNat, [1]⟩ : Instance ℕ))
      (encProd encIn encNat) (encInstance ℕ encNat) :=
    encInstance_mk_polyTime ℕ encNat hidx hp
      ((ComputableInPolyTime.listAppend encNat).comp (hpf.prod hmap))
      (ComputableInPolyTime.const [1])
  have hflt := computableInPolyTime_filterCoreHistory.comp
    ((ComputableInPolyTime.tail (encA := encProd encBits encBits)).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)))
  exact hinst.prod (hflt.prod
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)))

private theorem exists_computableInO_coreBranch (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    let encIn := Interaction.encReplyInput encBits
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun x : List Bool × (Interaction.History × List Bool) =>
          let p := honestPrime C x.1.length
          coreHistoryReply C wiring ⟨x.1.length, p, prefixInput p ++ x.1.map Bool.toNat, [1]⟩
            (filterCoreHistory x.2.1.tail) x.2.2)
        encIn encBits
        (fun x => P (S x.1.length + (encIn x).length))
        (fun x => P (S x.1.length + (encIn x).length)) := by
  intro encIn
  obtain ⟨Pc, hPc, hmPc, hcore⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  obtain ⟨Ph, hPh, hmPh, hprimeX⟩ :=
    exists_computableInO_honestPrime_replyInput C hd hw hpad S hdepth hwidth
  obtain ⟨db, _, hbdeg⟩ := (coreBranchArg_polyTime hpref).exists_degree
  obtain ⟨cb, dbl, hbl⟩ := (coreBranchArg_polyTime hpref).polyBounded_length.exists_le
  have hcomp := hcore.comp
    (hbdeg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod hprimeX))
  let P (m : ℕ) := m + Ph m + (42 * (m + 1) ^ 2) ^ db +
    Pc (2 * m + cb * (42 * (m + 1) ^ 2) ^ dbl) + 4
  have hPmono : Monotone P := fun _ _ h => by
    dsimp only [P]
    have := hmPh h
    gcongr
    exact hmPc (by gcongr)
  refine ⟨P, by dsimp only [P]; fun_prop, hPmono, hcomp.mono_le (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set m := S x.1.length + (encIn x).length
    have hpair := length_encProd_honestPrime_le hdepth hwidth x
    have hdb := Nat.pow_le_pow_left hpair db
    have hblx := (hbl (x, honestPrime C x.1.length)).trans
      (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left hpair dbl))
    have hsb := LayeredCircuit.sizeBound_le (C x.1.length) (hdepth x.1.length) (hwidth x.1.length)
    have hxn : x.1.length ≤ (Interaction.encReplyInput encBits x).length :=
      length_le_encProd_left encBits _ x
    have hc := hmPc (show x.1.length + (C x.1.length).sizeBound +
        (Interaction.encReplyInput (encInstance ℕ encNat)
          (⟨x.1.length, honestPrime C x.1.length,
            prefixInput (honestPrime C x.1.length) ++ x.1.map Bool.toNat, [1]⟩,
            (filterCoreHistory x.2.1.tail, x.2.2))).length ≤
        2 * m + cb * (42 * (m + 1) ^ 2) ^ dbl by
      dsimp only [m, encIn] at hblx ⊢
      omega)
    dsimp only [Function.comp_apply, encIn, P, m] at hdb hc ⊢
    omega

/-- **Native per-round `ComputableInOWithOutput` runtime certificate for `primeHistoryReply`**:
computes every message of the self-contained doubly-efficient GKR honest prover in time and space
polynomial in `S w.length + (Interaction.encReplyInput encBits x).length`. -/
theorem exists_computableInO_primeHistoryReply (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (dl : DelegatedLineProver C S) :
    let encIn := Interaction.encReplyInput encBits
    ∃ (pTime : List Bool × (Interaction.History × List Bool) → ℕ) (P : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun ⟨w, h, msg⟩ => primeHistoryReply C wiring dl prefixInput w h msg)
        encIn encBits pTime pTime ∧
      ∀ x, pTime x ≤ P (S x.1.length + (encIn x).length) := by
  intro encIn
  obtain ⟨Ph, hPh, hmPh, hprimeX⟩ :=
    exists_computableInO_honestPrime_replyInput C hd hw hpad S hdepth hwidth
  obtain ⟨Pd, hPd, hmPd, hdel⟩ :=
    exists_computableInO_delegatedBranch C hd hw hpad hdepth hwidth dl
  obtain ⟨Pc, hPc, hmPc, hcore⟩ :=
    exists_computableInO_coreBranch C hd hw hpad hlookup hpref S hdepth hwidth
  have hopen := hprimeX.of_enc_eq (g := fun x : List Bool × (Interaction.History × List Bool) =>
    encNat (honestPrime C x.1.length)) (encC := encBits) fun _ => rfl
  have hnilPt : ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) => decide (x.2.1 = []))
      encIn encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const [])
  have hsomePt : ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).isSome) encIn encBool :=
    ComputableInPolyTime.optionIsSome replyInput_decodeMsg_polyTime
  obtain ⟨dn, _, hndeg⟩ := hnilPt.exists_degree
  obtain ⟨dd, _, hddeg⟩ := hsomePt.exists_degree
  have hfin := (hndeg.inO.ite hopen (hddeg.inO.ite hdel hcore)).of_enc_eq (encC := encBits)
    (g := fun ⟨w, h, msg⟩ => primeHistoryReply C wiring dl prefixInput w h msg) fun x =>
    congrArg encBits (by
      rcases x with ⟨w, _ | ⟨e, rest⟩, m⟩
      · simp [primeHistoryReply]
      · cases hdec' : LineEquation.decodeRequestWord Decoder.nat m with
        | none => simp [primeHistoryReply, multiplexedHistoryReply, hdec']
        | some p =>
          rcases p with ⟨q, _ | _⟩ <;> simp [primeHistoryReply, multiplexedHistoryReply, hdec'])
  let P (m : ℕ) := (m + 1) ^ dn + (m + 1) ^ dd + Ph m + Pd m + Pc m
  have hPmono : Monotone P := fun _ _ h => by
    dsimp only [P]
    have := hmPh h
    have := hmPd h
    have := hmPc h
    gcongr
  refine ⟨_, P, by dsimp only [P]; fun_prop, hPmono, hfin, fun x => ?_⟩
  have hle : (encIn x).length + 1 ≤ S x.1.length + (encIn x).length + 1 := by omega
  have hdn := Nat.pow_le_pow_left hle dn
  have hdd := Nat.pow_le_pow_left hle dd
  dsimp only [encIn, P] at hdn hdd ⊢
  split_ifs <;> omega

/-- History-independent `poly((S w.length).log2 + msg.length)` bit-length bound on every
reply of `primeHistoryReply` (no factor linear in `w.length`). -/
theorem length_primeHistoryReply_le (C : ℕ → LayeredCircuit)
    (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ} (dl : DelegatedLineProver C S)
    (prefixInput : ℕ → List ℕ) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    ∃ R : ℕ → ℕ, Cslib.PolynomiallyBounded R ∧ Monotone R ∧
      ∀ w h msg, (primeHistoryReply C wiring dl prefixInput w h msg).length ≤
        R ((S w.length).log2 + msg.length) := by
  obtain ⟨cL, dL, hL⟩ := dl.limit_polyTime.polyBounded_length.exists_le
  let R (m : ℕ) : ℕ := (m + 3) * (11 * m + 12) + cL * (m + 1) ^ dL + 1
  refine ⟨R, by dsimp only [R]; fun_prop, fun _ _ h => by dsimp only [R]; gcongr,
    fun w h msg => ?_⟩
  set m := (S w.length).log2 + msg.length
  have hp_le := honestPrime_le_of_sizeBound C (hdepth w.length) (hwidth w.length)
  have hp_len := (length_encNat_le_of_le_forty_mul hp_le).trans
    (by omega : 11 * (S w.length).log2 + 11 ≤ 11 * m + 11)
  have hew := (elemWidth_le_mul_log2_add hp_le).trans
    (by omega : 11 * (S w.length).log2 + 12 ≤ 11 * m + 12)
  cases h with
  | nil =>
    have := (by omega : 11 * m + 11 ≤ 11 * m + 12).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < m + 3))
    dsimp only [primeHistoryReply, R]
    omega
  | cons _ rest =>
    dsimp only [primeHistoryReply, multiplexedHistoryReply]
    match hdec : LineEquation.decodeRequestWord Decoder.nat msg with
    | none =>
      have hcore := length_coreHistoryReply_le_of_width_le C wiring
        ⟨w.length, honestPrime C w.length,
          prefixInput (honestPrime C w.length) ++ w.map Bool.toNat, [1]⟩
        (filterCoreHistory rest) msg fun i hi => width_le_log2_of_pow_le (hwidth w.length i hi.le)
      have := Nat.mul_le_mul (show (S w.length).log2 + 3 ≤ m + 3 by omega) hew
      dsimp only [R] at hcore ⊢
      omega
    | some (_, none) =>
      simp only [List.length_singleton, R]
      omega
    | some (qEq, some subMsg) =>
      dsimp only
      split_ifs
      · have hqlen : (encLineEquation ℕ encNat qEq).length ≤ msg.length :=
          ((LineEquation.decodeRequestWord_eq_some_iff Decoder.nat msg (qEq, some subMsg)).mp hdec)
            ▸ LineEquation.length_encLineEquation_le_requestWord encNat qEq (some subMsg)
        have hlim := (dl.answer_length_le qEq subMsg).trans
          ((by simpa only [encUnary_apply, List.length_replicate] using hL qEq :
            dl.limit qEq ≤ cL * ((encLineEquation ℕ encNat qEq).length + 1) ^ dL).trans
            (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left
              (by omega : (encLineEquation ℕ encNat qEq).length + 1 ≤ m + 1) dL)))
        dsimp only [R, m] at hlim ⊢
        omega
      · simp

private theorem support_runWith_ofHistoryFun_bounds {α : Type}
    (reply : Interaction.History → List Bool → List Bool) {B B' : ℕ}
    (hrep : ∀ h m, m.length ≤ B → (reply h m).length ≤ B')
    (comp : FunctionOracleComp Unit α) :
    ∀ {n : ℕ}, comp.IsQueryBounded n →
      (comp.QueriesSatisfy fun req => req.2.length ≤ B) →
      ∀ (h : Interaction.History), (∀ e ∈ h, e.1.length ≤ B ∧ e.2.length ≤ B') →
        ∀ {out : α × Interaction.History},
          out ∈ (ProbOracleComp.runWith (Complexity.Prover.ofHistoryFun reply).respond
            comp h).support →
          out.2.length ≤ h.length + n ∧ ∀ e ∈ out.2, e.1.length ≤ B ∧ e.2.length ≤ B' := by
  induction comp with
  | pure a =>
    intro n _ _ h hh out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨Nat.le_add_right _ _, hh⟩
  | liftBind q next ih =>
    intro n hcnt hmsg h hh out hout
    rcases q with m | ⟨⟨⟩, m⟩
    · simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff] at hout
      rcases hout with ⟨x, _, hout⟩
      exact ih x ((OracleComp.IsCostBounded.liftBind_iff.mp hcnt).2 x)
        ((OracleComp.QueriesSatisfy.liftBind_iff.mp hmsg).2 x) h hh hout
    · obtain ⟨hn1, hcnt'⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hcnt
      obtain ⟨hmB, hmsg'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hmsg
      dsimp only [Sum.elim] at hn1 hmB hcnt'
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, Complexity.Prover.ofHistoryFun, PMF.pure_bind] at hout
      obtain ⟨hlen, hall⟩ := ih (reply h m) (hcnt' _) (hmsg' _) (h ++ [(m, reply h m)])
        (fun e he => by
          rcases List.mem_append.mp he with he | he
          · exact hh e he
          · obtain rfl := List.mem_singleton.mp he
            exact ⟨hmB, hrep h m hmB⟩) hout
      exact ⟨by simp only [List.length_append, List.length_singleton] at hlen; omega, hall⟩

private theorem length_le_support_runWith_ofHistoryFun {α : Type}
    (reply : Interaction.History → List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) :
    ∀ (h : Interaction.History) {out : α × Interaction.History},
      out ∈ (ProbOracleComp.runWith (Complexity.Prover.ofHistoryFun reply).respond
        comp h).support → h.length ≤ out.2.length := by
  induction comp with
  | pure a =>
    intro h out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact le_rfl
  | liftBind q next ih =>
    intro h out hout
    rcases q with m | ⟨⟨⟩, m⟩
    · simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff] at hout
      rcases hout with ⟨x, _, hout⟩
      exact ih x h hout
    · simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, Complexity.Prover.ofHistoryFun, PMF.pure_bind] at hout
      have hlen := ih (reply h m) (h ++ [(m, reply h m)]) hout
      simp only [List.length_append, List.length_singleton] at hlen
      omega

/-- Every execution of `primeGKRVerifier` against a history-based prover makes at least one
query (the opening prime-selection query in `primeOpenInst`). -/
theorem one_le_length_support_run_primeGKRVerifier (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (prefixInput : ℕ → List ℕ)
    (reply : Interaction.History → List Bool → List Bool) (w : List Bool)
    {out : Bool × Interaction.History}
    (hout : out ∈ ((Complexity.Prover.ofHistoryFun reply).run
      (primeGKRVerifier C check prefixInput w) []).support) :
    1 ≤ out.2.length := by
  simp only [Complexity.Prover.run, primeGKRVerifier, primeOpenInst, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Complexity.Prover.ofHistoryFun,
    PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, List.nil_append] at hout
  split_ifs at hout <;>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind] at hout <;>
    exact length_le_support_runWith_ofHistoryFun reply _ _ hout

private theorem totalTime_primeHistoryProver_le {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    {vTime : List Bool → ℕ} {Q : ℕ → ℕ}
    {pTime : List Bool × (Interaction.History × List Bool) → ℕ} {P_prov R : ℕ → ℕ}
    {reply : List Bool → Interaction.History → List Bool → List Bool}
    {V : List Bool → FunctionOracleComp Unit Bool}
    (hV : ComputesOracleInTimeOn encBits encBool vTime V)
    (hQ : Cslib.PolynomiallyBounded Q)
    (hvTime : ∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2)
    (hPprov : Cslib.PolynomiallyBounded P_prov) (hmPprov : Monotone P_prov)
    (hpTime : ∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length))
    (hR : Cslib.PolynomiallyBounded R) (hmR : Monotone R)
    (hRle : ∀ w h msg, (reply w h msg).length ≤ R ((S w.length).log2 + msg.length))
    (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n) :
    ∃ P_tot : ℕ → ℕ, Cslib.PolynomiallyBounded P_tot ∧
      ∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (S w.length) := by
  obtain ⟨cQ, dQ, hQle⟩ := (PolyBounded.of_polynomiallyBounded id hQ).exists_le
  let Vt (s : ℕ) : ℕ := (2 * s + 1) * (cQ * (s + 1) ^ dQ)
  let EntryMax (s : ℕ) : ℕ := 2 * Vt s + 1 + R (s + Vt s)
  let EncMax (s : ℕ) : ℕ := 2 * s + 1 + (2 * (Vt s * (2 * EntryMax s + 1)) + 1 + Vt s)
  let P_tot (s : ℕ) : ℕ := Vt s * (P_prov (s + EncMax s) + 1)
  refine ⟨P_tot, by dsimp only [P_tot, EncMax, EntryMax, Vt]; fun_prop, fun w out hout => ?_⟩
  set s := S w.length
  have hwn := hn w.length
  have hdn := hdepth w.length
  have hv_le : vTime w ≤ Vt s := (hvTime w).trans <| Nat.mul_le_mul (by omega) <|
    (hQle s.log2).trans (Nat.mul_le_mul_left cQ
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log2_le_self s) 1) dQ))
  obtain ⟨hcnt, hmsg⟩ := hV.query_bounds w
  obtain ⟨hlen, hall⟩ := support_runWith_ofHistoryFun_bounds (reply w)
    (fun h m hm => (hRle w h m).trans (hmR (Nat.add_le_add (Nat.log2_le_self s) (hm.trans hv_le))))
    (V w) hcnt hmsg [] (by simp) hout
  rw [List.length_nil, zero_add] at hlen
  refine ⟨hlen, (Finset.sum_le_sum fun k _ => ?_).trans <|
    (by simp : (∑ _ : Fin out.2.length, (P_prov (s + EncMax s) + 1)) =
      out.2.length * (P_prov (s + EncMax s) + 1)).trans_le
      (Nat.mul_le_mul_right _ (hlen.trans hv_le))⟩
  have hhenc := length_encList_le_mul (encProd encBits encBits)
    (show (out.2.take k.val).length ≤ Vt s by rw [List.length_take]; omega)
    (b := EntryMax s) fun e he => by
      have ⟨_, _⟩ := hall e (List.mem_of_mem_take he)
      simp only [EntryMax, length_encProd, encBits_apply]
      omega
  have := (hall _ (List.getElem_mem k.isLt)).1
  exact Nat.add_le_add_right ((hpTime _).trans (hmPprov (Nat.add_le_add_left (by
    simp only [Interaction.encReplyInput, EncMax, length_encProd, encBits_apply]
    omega) s))) 1

/-! ### Intermediate padded doubly-efficient GKR theorem (delegated line oracle) -/

private theorem roundComm_primeHistoryProver_le {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    {vTime : List Bool → ℕ} {Q_v Q_qb R : ℕ → ℕ}
    {reply : List Bool → Interaction.History → List Bool → List Bool}
    {V : List Bool → FunctionOracleComp Unit Bool}
    (hQv : Cslib.PolynomiallyBounded Q_v)
    (hvTime : ∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q_v (S w.length).log2)
    (hQqb : Cslib.PolynomiallyBounded Q_qb)
    (hqb : ∀ w, (V w).IsQueryBounded (((C w.length).depth + 1) * Q_qb (S w.length).log2))
    (hms : ∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q_qb (S w.length).log2)
    (hR : Cslib.PolynomiallyBounded R) (hmR : Monotone R)
    (hRle : ∀ w h msg, (reply w h msg).length ≤ R ((S w.length).log2 + msg.length)) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      (∀ w, (V w).IsQueryBounded (((C w.length).depth + 1) * Q (S w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (S w.length).log2) ∧
      ∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ ((C w.length).depth + 1) * Q (S w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (S w.length).log2 ∧ e.2.length ≤ Q (S w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((C w.length).depth + 1) * Q (S w.length).log2 := by
  let Q (m : ℕ) : ℕ := (Q_qb m + 1) * (Q_qb m + R (m + Q_qb m) + 1) + Q_v m
  have hQle (m : ℕ) : Q_qb m ≤ Q m ∧ R (m + Q_qb m) ≤ Q m ∧ Q_v m ≤ Q m := by
    have := Nat.le_mul_of_pos_left (Q_qb m + R (m + Q_qb m) + 1) (by omega : 0 < Q_qb m + 1)
    dsimp only [Q]
    omega
  refine ⟨Q, by dsimp only [Q]; fun_prop, fun w => (hvTime w).trans
      (Nat.mul_le_mul_left _ (hQle (S w.length).log2).2.2),
    fun w => (hqb w).mono (Nat.mul_le_mul_left _ (hQle (S w.length).log2).1),
    fun w => (hms w).mono fun _ h => h.trans (hQle (S w.length).log2).1,
    fun w out hout => ?_⟩
  set L := (S w.length).log2
  obtain ⟨hlen, hall⟩ := support_runWith_ofHistoryFun_bounds (reply w)
    (fun h m hm => (hRle w h m).trans (hmR (Nat.add_le_add_left hm L)))
    (V w) (hqb w) (hms w) [] (by simp) hout
  rw [List.length_nil, zero_add] at hlen
  refine ⟨hlen.trans (Nat.mul_le_mul_left _ (hQle L).1),
    fun e he => ⟨(hall e he).1.trans (hQle L).1, (hall e he).2.trans (hQle L).2.1⟩, ?_⟩
  refine ((by
    simpa only [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul (out.2.map fun e => e.1.length + e.2.length)
        (Q_qb L + R (L + Q_qb L) + 1) fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact Nat.le_succ_of_le (Nat.add_le_add (hall e he).1 (hall e he).2)
    : (out.2.map fun e => e.1.length + e.2.length).sum ≤
      out.2.length * (Q_qb L + R (L + Q_qb L) + 1)).trans
    (Nat.mul_le_mul_right _ hlen)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _))

/-- **Intermediate padded doubly-efficient GKR step** (tracking #892 ahead of
instantiation by a concrete log-space line prover and `BooleanLayering`):
for any padded uniform `LayeredCircuit` family `C` with binary-layer / unary-index
polynomial-time wiring, polynomial-time `p`-dependent input prefix `prefixInput`, size bound `S`,
and caller-supplied `poly(S n, p)`-time delegated line-equation checker `dl`, `primeGKRVerifier`
paired with `primeHistoryProver` achieves for a single `PolynomiallyBounded Q`:
1. verifier oracle-machine time `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`,
2. round count `((C w.length).depth + 1) * Q ((S w.length).log2)` and per-query message
   bit-length `Q ((S w.length).log2)` against every stateful `Complexity.Prover Unit` (no factor
   linear in `w.length`; `w.length` enters via `(C w.length).depth` and `(S w.length).log2`),
3. deterministic honest prover per-round `ComputableInOWithOutput` time `c * (pTime x + 1)` (for
   an existential constant `c`, with `pTime x ≤ P_prov (S |w| + |enc x|)`),
4. total deterministic prover work `∑ k, (pTime ... + 1)` across all rounds of every execution
   transcript bounded by `P_tot (S |w|)` (so actual total TM runtime is `≤ c * P_tot (S |w|)`, with
   at most `vTime w` rounds), together with honest-prover round count
   `((C w.length).depth + 1) * Q ((S w.length).log2)`, per-message bit-length
   `Q ((S w.length).log2)`, and total two-way transcript communication
   `((C w.length).depth + 1) * Q ((S w.length).log2)` (no factor linear in `w.length`),
5. perfect completeness (`acceptProb = 1`), and
6. soundness error `≤ 1 / 3` against every unbounded randomized stateful
   `Complexity.Prover Unit`. -/
theorem exists_doublyEfficientGKR_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (dl : DelegatedLineProver C S) :
    let V := primeGKRVerifier C (LineEquation.withMessages encNat dl.verifier dl.limit) prefixInput
    let reply := primeHistoryReply C wiring dl prefixInput
    ∃ (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      (∀ w, (V w).IsQueryBounded (((C w.length).depth + 1) * Q (S w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (S w.length).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((primeHistoryProver C wiring dl prefixInput w).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ ((C w.length).depth + 1) * Q (S w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (S w.length).log2 ∧ e.2.length ≤ Q (S w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((C w.length).depth + 1) * Q (S w.length).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (S w.length)) ∧
      (∀ w,
        (⟨w.length, honestPrime C w.length,
            prefixInput (honestPrime C w.length) ++ w.map Bool.toNat,
            [1]⟩ : Instance ℕ).CorrectOutputFor C →
        acceptProb (V w) (primeHistoryProver C wiring dl prefixInput w) = 1) ∧
      (∀ w,
        (∀ p : ℕ, p.Prime → 4 * layerCost (C w.length) ≤ p →
          p ≤ 8 * layerCost (C w.length) →
          ¬ (⟨w.length, p, prefixInput p ++ w.map Bool.toNat,
              [1]⟩ : Instance ℕ).CorrectOutputFor C) →
        ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  intro V reply
  have hcheck_ppt :=
    LineEquation.isOraclePPTOn_withMessages encNat dl.verifier_ppt dl.limit_polyTime
  obtain ⟨vTime, Q_v, hV, hQv, hvTime_v⟩ :=
    exists_time_primeGKRVerifier C hd hw hpad hcheck_ppt hpref S hn
  obtain ⟨Q_qb, hQqb, _, hqb, hms⟩ :=
    queryBounds_primeGKRVerifier C hcheck_ppt prefixInput S hn hdepth hwidth
  obtain ⟨pTime, P_prov, hPprov, hmPprov, hPcomp, hpTime⟩ :=
    exists_computableInO_primeHistoryReply C hd hw hpad hlookup hpref S hdepth hwidth dl
  obtain ⟨R, hR, hmR, hRle⟩ := length_primeHistoryReply_le C wiring dl prefixInput hdepth hwidth
  obtain ⟨Q, hQ, hvTime, hqbQ, hmsQ, hrc⟩ :=
    roundComm_primeHistoryProver_le hQv hvTime_v hQqb hqb hms hR hmR hRle
  obtain ⟨P_tot, hPtot, htot⟩ :=
    totalTime_primeHistoryProver_le hV hQ hvTime hPprov hmPprov hpTime hR hmR hRle hn hdepth
  refine ⟨vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hqbQ, hmsQ, hPprov, hmPprov, hPtot,
    hPcomp, hpTime, fun w out hout => ?_, fun w hcorr =>
      acceptProb_primeGKRVerifier_primeHistoryProver C wiring dl prefixInput w hcorr
        fun g r hr a b c => hcorrect w.length g r hr a b c,
    fun w hfalse P => acceptProb_primeGKRVerifier_sound C _
      (fun q hq P' => LineEquation.withMessages_sound encNat dl.limit q _ (dl.sound q hq) P')
      prefixInput w hfalse P⟩
  dsimp only [primeHistoryProver, V] at hout
  obtain ⟨hlen_t, htot_t⟩ := htot w out hout
  obtain ⟨hlen_q, hmsg_q, hcomm_q⟩ := hrc w out hout
  exact ⟨hlen_t, hlen_q, hmsg_q, hcomm_q, htot_t⟩

/-! ### Log-space-uniform instantiation via `WiringSpace` and `DSPACE` -/

private theorem two_pow_lineSpaceBound_le {C : ℕ → LayeredCircuit} {q : LineEquation ℕ} {s : ℕ}
    (hn : q.index ≤ s) (hd : (C q.index).depth ≤ s)
    (hw : ∀ i ≤ (C q.index).depth, 2 ^ (C q.index).width i ≤ s)
    (hl : q.layer < (C q.index).depth) :
    2 ^ lineSpaceBound encNat C q ≤
      32 * (s + q.modulus + (encLineEquation ℕ encNat q).length + 1) ^ 7 := by
  set M := s + q.modulus + (encLineEquation ℕ encNat q).length + 1
  have h1 : 2 ^ q.index.size ≤ 2 * M := (Nat.two_pow_size_le _).trans (by omega)
  have h2 : 2 ^ q.layer.size ≤ 2 * M := (Nat.two_pow_size_le _).trans (by omega)
  have h3 : 2 ^ q.modulus.size ≤ 2 * M := (Nat.two_pow_size_le _).trans (by omega)
  have h4 : 2 ^ (C q.index).depth.size ≤ 2 * M := (Nat.two_pow_size_le _).trans (by omega)
  have h5 : 2 ^ (if q.layer < (C q.index).depth ∧ 0 < q.modulus then
        (C q.index).width (q.layer + 1) + (C q.index).width q.layer else 0) ≤ M * M := by
    split_ifs
    · rw [pow_add]
      exact Nat.mul_le_mul ((hw _ hl).trans (by omega)) ((hw _ hl.le).trans (by omega))
    · exact Nat.mul_pos (by omega) (by omega)
  have h6 : 2 ^ (encLineEquation ℕ encNat q).length.log2 * 2 ≤ 2 * M := by
    rw [← pow_succ]
    exact (Nat.two_pow_log2_succ_le _).trans (by omega)
  simp only [lineSpaceBound, encNat_apply, Nat.size_eq_bits_len, pow_add, pow_one]
  rw [mul_assoc]
  calc _ ≤ (2 * M) * (2 * M) * (2 * M) * (2 * M) * (M * M) * (2 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
    _ = 32 * M ^ 7 := by ring

private theorem exists_computableInO_layerGuardedAnswer {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    {answer : LineEquation ℕ → List Bool → List Bool} {dA : ℕ}
    (hans : ComputableInOWithOutput (fun p : LineEquation ℕ × List Bool => answer p.1 p.2)
      (encProd (encLineEquation ℕ encNat) encBits) encBits
      (fun p => 2 ^ (dA * lineSpaceBound encNat C p.1) *
        ((encProd (encLineEquation ℕ encNat) encBits p).length + 1) ^ dA)
      (fun p => 2 ^ (dA * lineSpaceBound encNat C p.1) *
        ((encProd (encLineEquation ℕ encNat) encBits p).length + 1) ^ dA)) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun p : LineEquation ℕ × List Bool =>
          if p.1.layer < (C p.1.index).depth then answer p.1 p.2 else [])
        (encProd (encLineEquation ℕ encNat) encBits) encBits
        (fun x => P (S x.1.index + x.1.modulus +
          (encProd (encLineEquation ℕ encNat) encBits x).length))
        (fun x => P (S x.1.index + x.1.modulus +
          (encProd (encLineEquation ℕ encNat) encBits x).length)) := by
  let encReq := encProd (encLineEquation ℕ encNat) encBits
  have hguard_pt : ComputableInPolyTime
      (fun p : LineEquation ℕ × List Bool => decide (p.1.layer < (C p.1.index).depth))
      encReq encBool :=
    ComputableInPolyTime.binary_lt'
      (encLineEquation_layer_polyTime ℕ encNat (ComputableInPolyTime.fst _ _))
      (hd.comp (encLineEquation_index_polyTime ℕ encNat (ComputableInPolyTime.fst _ _)))
  obtain ⟨dg, _, hgdeg⟩ := hguard_pt.exists_degree
  have hite := (hgdeg.inO.ite hans (ComputableInOWithOutput.const [])).of_enc_eq
    (encC := encBits)
    (g := fun p : LineEquation ℕ × List Bool =>
      if p.1.layer < (C p.1.index).depth then answer p.1 p.2 else []) fun p => by
    simp only [decide_eq_true_eq]
  let P (m : ℕ) : ℕ := (m + 1) ^ dg + 32 ^ dA * (m + 1) ^ (8 * dA) + (m + 1)
  have hPmono : Monotone P := fun a b hab => by dsimp only [P]; gcongr
  refine ⟨P, by dsimp only [P]; fun_prop, hPmono, hite.mono_le (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set L := (encReq x).length
    set N := S x.1.index + x.1.modulus + L
    have hL : L + 1 ≤ N + 1 := by omega
    have hgp : (L + 1) ^ dg ≤ (N + 1) ^ dg := Nat.pow_le_pow_left hL dg
    dsimp only [encReq, P] at hgp ⊢
    split_ifs with hlt
    · have hqlen : (encLineEquation ℕ encNat x.1).length ≤ L :=
        length_le_encProd_left (encLineEquation ℕ encNat) encBits x
      have hsp : 2 ^ lineSpaceBound encNat C x.1 ≤ 32 * (N + 1) ^ 7 :=
        (two_pow_lineSpaceBound_le (hn x.1.index) (hdepth x.1.index) (hwidth x.1.index)
          (decide_eq_true_eq.mp hlt)).trans
          (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 7))
      have hterm : 2 ^ (dA * lineSpaceBound encNat C x.1) * (L + 1) ^ dA ≤
          32 ^ dA * (N + 1) ^ (8 * dA) := by
        have h1 : (2 ^ lineSpaceBound encNat C x.1) ^ dA * (L + 1) ^ dA ≤
            (32 * (N + 1) ^ 7) ^ dA * (N + 1) ^ dA :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hsp dA) (Nat.pow_le_pow_left hL dA)
        rw [Nat.mul_comm dA, pow_mul]
        refine h1.trans_eq ?_
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add,
          show 7 * dA + dA = 8 * dA by omega]
      dsimp only [L, N, encReq] at hgp hterm ⊢
      omega
    · dsimp only [L, N, encReq] at hgp ⊢
      omega

private theorem nonempty_delegatedLineProver_of_lineSpace {C : ℕ → LayeredCircuit}
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hline : ∃ dec : LineEquation ℕ → Bool,
      ComputableInSpaceWithOutput dec (encLineEquation ℕ encNat) encBool
        (lineSpaceBound encNat C) ∧
      ∀ q, dec q = true ↔ q.Correct C)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    Nonempty (DelegatedLineProver C S) := by
  obtain ⟨dec, hdec_sp, hdec_iff⟩ := hline
  have hs_pt := computableInPolyTime_lineSpaceBound_unary hd hw
  have hr_pt : ComputableInPolyTime
      (fun q : LineEquation ℕ => 5 + ((C q.index).depth).size)
      (encLineEquation ℕ encNat) encUnary :=
    ComputableInPolyTime.unary_add' (.const 5)
      (ComputableInPolyTime.binary_size.comp
        (hd.comp (encLineEquation_index_polyTime ℕ encNat ComputableInPolyTime.id')))
  obtain ⟨V, answer, limit, hV, hlim_pt, hlim_le, _, ⟨dA, hans⟩, hcomp, hsound⟩ :=
    exists_stateless_doublyEfficient_of_computableInSpace_polyTime
      (A := {q : LineEquation ℕ | q.Correct C})
      ⟨dec, hdec_sp, fun q => (hdec_iff q).symm⟩ hs_pt hr_pt
  let answer' (q : LineEquation ℕ) (msg : List Bool) : List Bool :=
    if q.layer < (C q.index).depth then answer q msg else []
  refine ⟨{
    verifier := V
    answer := answer'
    limit := limit
    verifier_ppt := hV
    limit_polyTime := hlim_pt
    answer_length_le := fun q msg => by
      dsimp only [answer']
      split_ifs
      · exact hlim_le q msg
      · exact Nat.zero_le _
    complete := fun q hq => by
      have hlt : q.layer < (C q.index).depth := hq.1
      simpa only [answer', hlt, ↓reduceIte] using hcomp q hq
    sound := fun q hq P => (hsound q hq P).trans (one_third_pow_five_add_size_le _)
    answer_time := exists_computableInO_layerGuardedAnswer hd hn hdepth hwidth hans
  }⟩

private theorem nonempty_delegatedLineProver_of_unaryWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hd_space : ComputableInSpaceWithOutput (fun n => (C n).depth) encNat encNat
      fun n => n.size + ((C n).depth).size)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hw_space : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encNat
      fun q => q.1.size + q.2.size + (C q.1).width q.2)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    Nonempty (DelegatedLineProver C S) :=
  nonempty_delegatedLineProver_of_lineSpace hd hw
    (exists_computableInSpace_lineEquation_of_unaryWiring hd_space hw_space hlookup hcorrect)
    S hn hdepth hwidth

/-- **Intermediate padded log-space-uniform doubly-efficient GKR step** (tracking #892 ahead of
composition with `BooleanLayering` for unpadded `Circuit.IsLogspaceUniform` and
`LogspaceUniformNCAll`): instantiates `exists_doublyEfficientGKR_of_paddedWiring` with the
`DSPACE`/`WiringSpace` line-equation prover and internal AKS-verified prime selection.

Assuming:
* compact binary-index `depth` and `width` polynomial-time and linear-in-size space certificates
  (`hd`, `hd_space`, `hw`, `hw_space`),
* interior-layer padding `hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1`,
* unary-index log-space wiring (`encWiringQuery ℕ encUnary encNat`) matching `(C n).isWiring`,
* polynomial-time `p`-dependent input prefix `prefixInput`, and
* size bound `S` dominating `n`, depth, and `2 ^ width`,

produces uniform verifier `V` and deterministic prover `reply` for fixed target output `[1]`:
1. verifier oracle-machine time `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)` for
   a single `PolynomiallyBounded Q`,
2. round count `((C w.length).depth + 1) * Q ((S w.length).log2)` and per-query message
   bit-length `Q ((S w.length).log2)` against every stateful `Complexity.Prover Unit` (no factor
   linear in `w.length`; `w.length` enters via `(C w.length).depth` and `(S w.length).log2`),
3. honest prover per-round `ComputableInOWithOutput` time `c * (pTime x + 1)` (for an existential
   constant `c`, with `pTime x ≤ P_prov (S |w| + |enc x|)`),
4. total honest prover transcript work `∑ k, (pTime ... + 1) ≤ P_tot (S |w|)` across at most
   `vTime w` rounds (so actual total TM runtime is `≤ c * P_tot (S |w|)`), together with
   honest-prover round count `((C w.length).depth + 1) * Q ((S w.length).log2)`, per-message
   bit-length `Q ((S w.length).log2)`, and total two-way transcript communication
   `((C w.length).depth + 1) * Q ((S w.length).log2)` (no factor linear in `w.length`),
5. perfect completeness (`acceptProb = 1`) at canonical `honestPrime C w.length`, and
6. soundness error `≤ 1 / 3` against every unbounded randomized stateful `Complexity.Prover Unit`
   when `[1]` fails at every prime `p ∈ [4 * layerCost (C w.length), 8 * layerCost (C w.length)]`.

Does not certify verifier work-space or public-coin transcripts. -/
theorem exists_doublyEfficientGKR_of_paddedLogSpaceWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hd_space : ComputableInSpaceWithOutput (fun n => (C n).depth) encNat encNat
      fun n => n.size + ((C n).depth).size)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hw_space : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encNat
      fun q => q.1.size + q.2.size + (C q.1).width q.2)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      (∀ w, (V w).IsQueryBounded (((C w.length).depth + 1) * Q (S w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (S w.length).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ ((C w.length).depth + 1) * Q (S w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (S w.length).log2 ∧ e.2.length ≤ Q (S w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((C w.length).depth + 1) * Q (S w.length).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (S w.length)) ∧
      (∀ w,
        (⟨w.length, honestPrime C w.length,
            prefixInput (honestPrime C w.length) ++ w.map Bool.toNat,
            [1]⟩ : Instance ℕ).CorrectOutputFor C →
        acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w,
        (∀ p : ℕ, p.Prime → 4 * layerCost (C w.length) ≤ p →
          p ≤ 8 * layerCost (C w.length) →
          ¬ (⟨w.length, p, prefixInput p ++ w.map Bool.toNat,
              [1]⟩ : Instance ℕ).CorrectOutputFor C) →
        ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨dl⟩ := nonempty_delegatedLineProver_of_unaryWiring C hd hd_space hw hw_space
    hlookup hcorrect S hn hdepth hwidth
  have h := exists_doublyEfficientGKR_of_paddedWiring C hd hw hpad hlookup.computableInPolyTime
    hcorrect hpref S hn hdepth hwidth dl
  dsimp only [primeHistoryProver] at h
  exact ⟨_, _, h⟩

end Cslib.Interactive.GKR
