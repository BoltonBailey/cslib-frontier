/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Interactive.GKR.ConfigEncoding
public import CslibFrontier.Computability.Interactive.GKR.ConfigMachine
public import CslibFrontier.Computability.Interactive.GKR.MatrixPowerIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Computability.Interactive.GKR.ConfigEval
import CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Doubly-efficient interactive proof step for `DSPACE(s)` (`poly(n, s)` verifier time)

A `poly(|enc a|, s)`-verifier-time doubly-efficient interactive-proof step for bounded
deterministic space after [Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], §4.1–§4.2
(Theorem 4.4 is the target objective; paywalled J. ACM 2015 pagination not verified firsthand; cf.
ECCC TR17-108 rev. 1, §4.2). This module is an intermediate step rather than the full cited
Theorem 4.4 endpoint:
* verifier runtime is `poly(|enc a|, s |enc a|)` (`ComputesOracleInTimeOn` / `IsOraclePPTOn`,
  rather than `n · poly(s)`), with no verifier work-space, round-count, or public-coin
  certificate;
* the space bound `s` is assumed unary-computable in `poly(n, s n)` time (`ComputableInO` or
  `ComputableInPolyTime`) rather than general space-constructibility;
* total honest-prover work across `≤ tV a` queries is bounded against `tV a` times the
  per-message `ComputableInOWithOutput` bound function (up to the existential constant factor of
  `ComputableInOWithOutput`).

Tightening verifier time/workspace and formal `CslibFrontierResults` inventory registration remain
tracked under #16476 and #892.

Instantiating the doubly-efficient repeated-squaring matrix-power protocol
(`Cslib.Interactive.GKR.MatrixPower.exists_doublyEfficient_wordVerifier`) on the bit-local
configuration transition matrix of a deterministic work-space-`s` multi-tape Turing machine
(`Cslib.Interactive.GKR.ConfigMachine`, `Cslib.Interactive.GKR.ConfigEval`):

1. **History-carrying stateless-prover wrapper.** Wrapping `MatrixPower.wordVerifier` so the
   verifier itself forwards the bounded reversed interaction history alongside each message
   converts the history-based honest prover `MatrixPower.honestProver` into a deterministic
   stateless prover (`Cslib.Complexity.Prover.stateless`), preserving strict oracle-PPT efficiency,
   perfect completeness, and soundness against every unbounded stateful prover.
2. **Configuration-graph instantiation.** For any fixed deterministic `k`-work-tape machine `tm`,
   its bit-local configuration transition matrix on input `w` and work-space bound `S` has
   dimension `m = configBits k State |w| S = O(S + log₂(|w| + 2))`, row sums at most `1`, a
   polynomial-time modular multilinear extension evaluator (`ConfigEval.evalConfigMLEMod`), and
   start/accept entry `(M ^ 2 ^ m)[start, accept] = 1 ↔ tm.toMultiTapeNTM.Accepts w`.
3. **Sequential amplification and native resource bounds.** Composing with
   `Cslib.Complexity.sequentialRepeat` yields soundness `(1 / 3) ^ r(a)` while preserving exact
   completeness `1` and the stateless-prover interface matching
   `Cslib.Interactive.GKR.exists_statelessLineVerifier`. Verifier time is `poly(|enc a|, s a, r a)`
   via `Cslib.Probability.ComputesOracleInTimeOn` (upgrading to `Cslib.Probability.IsOraclePPTOn`
   when `s` and `r` are unary polynomial-time), and honest prover time is
   `2 ^ O(s a + log₂(|enc a| + 2))` via `Turing.MultiTapeTM.ComputableInOWithOutput`.

## Main results

* `Cslib.Interactive.GKR.exists_stateless_doublyEfficient_of_computableInSpace`: general
  input-indexed `poly(|enc a|, s a, r a)`-verifier-time bounded-space step with sequential
  amplification, explicit `ComputesOracleInTimeOn` verifier clock, and
  `ComputableInOWithOutput` stateless honest prover.
* `Cslib.Interactive.GKR.exists_stateless_doublyEfficient_of_computableInSpace_polyTime`:
  `IsOraclePPTOn` specialization when the space and repetition bounds are computable in unary
  polynomial time.
* `Cslib.Interactive.GKR.exists_doublyEfficient_of_mem_DSPACE`: `poly(|enc a|, s |enc a|)`-verifier
  step for `A ∈ DSPACE enc s` after GKR §4.1–§4.2 with soundness `≤ 1 / 3`, completeness `1`, and
  `2 ^ O(s |enc a| + log₂(|enc a| + 2))` honest prover time.
* `Cslib.Interactive.GKR.exists_doublyEfficient_of_mem_DSPACE_polyTime`: `IsOraclePPTOn` and
  sequentially amplified `(1 / 3) ^ r a` specialization for `A ∈ DSPACE enc s` with unary
  polynomial-time `s` and `r`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
-/

public section

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Complexity.Interaction (History encReplyInput)
open scoped ENNReal Fin.NatCast

namespace Cslib.Interactive.GKR

open ConfigEncoding ConfigMachine ConfigEval MatrixPower

/-! ### Elementary growth helpers -/

section GrowthHelpers

private theorem add_add_one_pow_le_two_pow_mul (a b d : ℕ) :
    (a + b + 1) ^ d ≤ 2 ^ (d * b) * (a + 1) ^ d := by
  have h1 : a + b + 1 ≤ 2 ^ b * (a + 1) := by
    have hb : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
    nlinarith
  calc (a + b + 1) ^ d
      ≤ (2 ^ b * (a + 1)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ (d * b) * (a + 1) ^ d := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm b d]

private theorem add_one_pow_le_two_pow_log2 (n d : ℕ) :
    (n + 1) ^ d ≤ 2 ^ d * 2 ^ (d * Nat.log2 (n + 2)) := by
  have hlt : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have h1 : n + 1 ≤ 2 * 2 ^ Nat.log2 (n + 2) := by
    rw [pow_succ'] at hlt
    omega
  calc (n + 1) ^ d
      ≤ (2 * 2 ^ Nat.log2 (n + 2)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ d * 2 ^ (d * Nat.log2 (n + 2)) := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (Nat.log2 (n + 2)) d]

private theorem mul_pow_comp_le {x y c K d D : ℕ} (hxy : x ≤ K * (y + 1)) (hK : 1 ≤ K)
    (hd : d ≤ D) : c * x ^ d ≤ c * K ^ D * (y + 1) ^ D := by
  calc c * x ^ d
      ≤ c * (K * (y + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy d)
    _ = c * K ^ d * (y + 1) ^ d := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ c * K ^ D * (y + 1) ^ D :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hK hd))
          (Nat.pow_le_pow_right (Nat.succ_pos y) hd)

end GrowthHelpers

/-! ### History-carrying stateless-prover wrapper -/

section HistoryWrapper

private abbrev encHistQuery : History × List Bool ↪ List Bool :=
  encProd (encList (encProd encBits encBits)) encBits

private def decHistQuery : Decoder encHistQuery :=
  Decoder.pair (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)) Decoder.bits

private noncomputable def historyStep (cap : ℕ) (req : Unit × List Bool) :
    StateT History (FunctionOracleComp Unit) (List Bool) := fun revHist => do
  let reply ← List.take cap <$> ProbOracleComp.query ((), encHistQuery (revHist, req.2))
  pure (reply, (req.2, reply) :: revHist)

private noncomputable def withHistory (V : FunctionOracleComp Unit Bool) (cap : ℕ) :
    FunctionOracleComp Unit Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (historyStep cap)) V).run []

private theorem isOraclePPTOn_withHistory {β : Type} {encB : β ↪ List Bool}
    {V : β → FunctionOracleComp Unit Bool} {cap : β → ℕ}
    (hV : IsOraclePPTOn encB encBool V) (hcap : ComputableInPolyTime cap encB encUnary) :
    IsOraclePPTOn encB encBool (fun b => withHistory (V b) (cap b)) := by
  have hq : ComputableInPolyTime
      (fun p : β × (Unit × List Bool) × History => encHistQuery (p.2.2, p.2.1.2))
      (encHandlerCall encB (encFinEnum Unit) (encList (encProd encBits encBits))) encBits := by
    have hpair : ComputableInPolyTime
        (fun p : β × (Unit × List Bool) × History => (p.2.2, p.2.1.2))
        (encHandlerCall encB (encFinEnum Unit) (encList (encProd encBits encBits)))
        encHistQuery := by
      dsimp only [encHandlerCall, encHistQuery]
      polytime
    exact hpair.of_enc_eq fun _ => rfl
  have hstep : IsOraclePPTOn
      (encHandlerCall encB (encFinEnum Unit) (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨b, req, revHist⟩ => historyStep (cap b) req revHist) := by
    dsimp only [encHandlerCall]
    realize_ppt [historyStep]
  have hcapB : PolyBounded (fun p : β × List Bool => (encProd encB encBits p).length)
      (fun p => cap p.1) := by
    obtain ⟨c, d, hc⟩ := hcap.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le c d fun p => ?_
    have hl : (encB p.1).length ≤ (encProd encB encBits p).length :=
      length_le_encProd_left encB encBits p
    simpa only [encUnary_apply, List.length_replicate] using
      (hc p.1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  have hbound : PolyBounded (fun p : β × List Bool => (encProd encB encBits p).length)
      (fun ⟨b, w⟩ => 2 * w.length + 1 + cap b) := by
    change PolyBounded (fun p : β × List Bool => (encProd encB encBits p).length)
      (fun p => 2 * p.2.length + 1 + cap p.1)
    growth_poly
  have hrun := hV.run_interpret_preprocess_open_of_cons_le
    (entryEncoding := encProd encBits encBits) (operationEncoding := encFinEnum Unit)
    (handler := fun b req revHist => historyStep (cap b) req revHist)
    (entryBound := fun b w => 2 * w.length + 1 + cap b)
    ComputableInPolyTime.id' hstep (ComputableInPolyTime.const []) hbound
    (fun b req revHist result hres => by
      supp_cases hres [historyStep] with ⟨_, ⟨r, -, rfl⟩, rfl⟩
      refine Or.inr ⟨(req.2, List.take (cap b) r), rfl, ?_⟩
      have htake : (List.take (cap b) r).length ≤ cap b := List.length_take_le _ _
      enc_len [htake])
  exact hrun.map (ComputableInPolyTime.fst encBool (encList (encProd encBits encBits)))

private theorem acceptProb_withHistory_le (V : FunctionOracleComp Unit Bool) (cap : ℕ)
    {δ : ℝ≥0∞} (hs : ∀ P : Complexity.Prover Unit, acceptProb V P ≤ δ)
    (P : Complexity.Prover Unit) :
    acceptProb (withHistory V cap) P ≤ δ := by
  let P' : Complexity.Prover Unit :=
    { State := History × P.State
      init := ([], P.init)
      respond := fun q st =>
        (ProbOracleComp.runWith P.respond ((historyStep cap q).run st.1) st.2).map
          fun ⟨⟨a, b⟩, c⟩ => (a, b, c) }
  have heq : acceptProb (withHistory V cap) P = acceptProb V P' := by
    simp only [acceptProb, withHistory, Complexity.Prover.run_eq_runWith,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    rfl
  rw [heq]
  exact hs P'

private theorem acceptProb_withHistory_stateless (V : FunctionOracleComp Unit Bool) (cap : ℕ)
    (reply : History → List Bool → List Bool) (hcap : ∀ h msg, (reply h msg).length ≤ cap) :
    acceptProb (withHistory V cap)
      (Complexity.Prover.stateless fun r =>
        let q := decHistQuery.decode r.2
        reply q.1.reverse q.2) =
      acceptProb V (Complexity.Prover.ofHistoryFun reply) := by
  let ans : Unit × List Bool → List Bool := fun r =>
    let q := decHistQuery.decode r.2
    reply q.1.reverse q.2
  let oracle₁ : Unit × List Bool → StateT (History × Unit) PMF (List Bool) := fun q st =>
    (ProbOracleComp.runWith (Complexity.Prover.stateless ans).respond
      ((historyStep cap q).run st.1) st.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
  have horacle₁ (q : Unit × List Bool) (revHist : History) :
      oracle₁ q (revHist, ()) = PMF.pure
        (reply revHist.reverse q.2, ((q.2, reply revHist.reverse q.2) :: revHist, ())) := by
    simp only [oracle₁, historyStep, StateT.run, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Complexity.Prover.stateless,
      PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, Prod.map, id_eq, ans,
      decHistQuery.decode_enc, List.take_of_length_le (hcap revHist.reverse q.2)]
  have hsim := ProbOracleComp.runWith_map_state oracle₁
    (Complexity.Prover.ofHistoryFun reply).respond (fun s : History × Unit => s.1.reverse)
    (fun q ⟨revHist, u⟩ => by
      cases u
      rw [horacle₁, PMF.pure_map]
      simp [Complexity.Prover.ofHistoryFun, List.reverse_cons]) V ([], ())
  have hfst : (ProbOracleComp.runWith oracle₁ V ([], ())).map Prod.fst =
      ((Complexity.Prover.ofHistoryFun reply).run V []).map Prod.fst := by
    have h := congrArg (PMF.map Prod.fst) hsim
    rw [PMF.map_comp] at h
    exact h
  have hmain : acceptProb (withHistory V cap) (Complexity.Prover.stateless ans) =
      (ProbOracleComp.runWith oracle₁ V ([], ())).map Prod.fst true := by
    simp only [acceptProb, withHistory, Complexity.Prover.run_eq_runWith,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    rfl
  rw [hmain, hfst]
  rfl

end HistoryWrapper

/-! ### Configuration transition matrix family and instances -/

section ConfigMatrix

/-- Pair `(w, S)` indexing bit-local configuration graphs of space-bounded machines. -/
abbrev ConfigIndex := List Bool × ℕ

/-- Standard `(encBits, encUnary)` encoding for `ConfigIndex`. -/
abbrev encConfigIndex : ConfigIndex ↪ List Bool := encProd encBits encUnary

private theorem stepMatrix_map_natCast {ι : Type*} [DecidableEq ι] (p : ℕ) (f : ι → ι) :
    (stepMatrix ℕ f).map (Nat.cast : ℕ → ZMod p) = stepMatrix (ZMod p) f := by
  ext a b
  simp only [Matrix.map_apply, stepMatrix_apply]
  split_ifs <;> simp

private theorem vecOfList_add (p m : ℕ) (pt : List ℕ) :
    vecOfList p (m + m) pt =
      Fin.append (vecOfList p m (pt.take m)) (vecOfList p m (pt.drop m)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]
  · rw [Fin.append_right]
    simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

/-- Bit-local configuration transition-matrix family for deterministic `k`-tape machine `tm`. -/
noncomputable def configFamily {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : MatrixPower.Family ConfigIndex where
  dim ι := configBits k State ι.1.length ι.2
  steps ι := configBits k State ι.1.length ι.2
  matrix ι := stepMatrix ℕ (bitStepFin (k := k) (b := windowBits ι.2)
    (bq := stateBits State) (bin := inputPosBits ι.1.length) (localNext tm ι.1))
  evalBase ι p pt :=
    let m := configBits k State ι.1.length ι.2
    evalConfigMLEMod tm ⟨ι.1, ι.2, p, pt.take m, pt.drop m⟩
  evalBase_spec ι p hp pt := by
    have : NeZero p := ⟨hp.ne_zero⟩
    dsimp only
    rw [vecOfList_add]
    have hmap : (stepMatrix ℕ (bitStepFin (k := k) (b := windowBits ι.2) (bq := stateBits State)
        (bin := inputPosBits ι.1.length) (localNext tm ι.1))).map (Nat.cast : ℕ → ZMod p) =
        stepMatrix (ZMod p) (bitStepFin (k := k) (b := windowBits ι.2) (bq := stateBits State)
        (bin := inputPosBits ι.1.length) (localNext tm ι.1)) :=
      stepMatrix_map_natCast p _
    change _ = MvPolynomial.eval _ (multilinearExtension (MatrixPower.table
      ((stepMatrix ℕ (bitStepFin (k := k) (b := windowBits ι.2) (bq := stateBits State)
        (bin := inputPosBits ι.1.length) (localNext tm ι.1))).map (Nat.cast : ℕ → ZMod p))))
    rw [hmap]
    exact natCast_evalConfigMLEMod tm
      ⟨ι.1, ι.2, p, pt.take (configBits k State ι.1.length ι.2),
        pt.drop (configBits k State ι.1.length ι.2)⟩

/-- Dimension of `configFamily tm` at `ι`. -/
theorem configFamily_dim {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    (ι : ConfigIndex) : (configFamily tm).dim ι = configBits k State ι.1.length ι.2 := by rfl

/-- Squaring step count of `configFamily tm` at `ι`. -/
theorem configFamily_steps {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) :
    (configFamily tm).steps ι = configBits k State ι.1.length ι.2 := by rfl

/-- Every row of `configFamily tm` has sum at most `1` (deterministic transitions). -/
theorem configFamily_rowSum {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex)
    (u : Fin ((configFamily tm).dim ι) → Bool) :
    ∑ v, (configFamily tm).matrix ι u v ≤ 1 := by
  let f : BitString (slotCount k (windowBits ι.2) (stateBits State) (inputPosBits ι.1.length)) →
      BitString (slotCount k (windowBits ι.2) (stateBits State) (inputPosBits ι.1.length)) :=
    bitStepFin (localNext tm ι.1)
  change ∑ v : BitString _, (if f u = v then (1 : ℕ) else 0) ≤ 1
  simp

/-- `configBits k State n S` is computable in polynomial time from unary `(n, S)`. -/
theorem configBits_pt (k : ℕ) (State : Type) [Fintype State] :
    ComputableInPolyTime (fun p : ℕ × ℕ => configBits k State p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => windowBits p.2)
      (encProd encUnary encUnary) encUnary := by polytime [windowBits]
  have hbin : ComputableInPolyTime (fun p : ℕ × ℕ => inputPosBits p.1)
      (encProd encUnary encUnary) encUnary := by polytime [inputPosBits]
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ windowBits p.2)
      (encProd encUnary encUnary) encUnary :=
    (binary_min_unary' (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => 16 * p.2 + 10)
      (encProd encUnary encUnary) encUnary) (by polytime)).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_eq_right (two_pow_windowBits_le p.2)).symm
  polytime [configBits, slotCount]

private theorem computableInPolyTime_configBits (k : ℕ) (State : Type) [Fintype State] :
    ComputableInPolyTime (fun ι : ConfigIndex => configBits k State ι.1.length ι.2)
      encConfigIndex encUnary :=
  ((configBits_pt k State).comp ((ComputableInPolyTime.length_bits.comp
    (ComputableInPolyTime.fst encBits encUnary)).prod
    (ComputableInPolyTime.snd encBits encUnary))).of_enc_eq fun _ => rfl

/-- `configFamily tm` satisfies `Family.IsPolyTime encConfigIndex`. -/
theorem configFamily_isPolyTime {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : (configFamily tm).IsPolyTime encConfigIndex where
  dim := computableInPolyTime_configBits k State
  steps := computableInPolyTime_configBits k State
  evalBase := by
    have hdim : ComputableInPolyTime
        (fun q : ConfigIndex × ℕ × List ℕ => configBits k State q.1.1.length q.1.2)
        (encProd encConfigIndex (encProd encNat encNatList)) encUnary :=
      (computableInPolyTime_configBits k State).comp (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime
        (fun q : ConfigIndex × ℕ × List ℕ =>
          let m := configBits k State q.1.1.length q.1.2
          (⟨q.1.1, q.1.2, q.2.1, q.2.2.take m, q.2.2.drop m⟩ : ConfigMLEQuery))
        (encProd encConfigIndex (encProd encNat encNatList)) encConfigMLEQuery := by
      polytime
    exact (computableInPolyTime_evalConfigMLEMod tm).comp hq

private noncomputable def startPrefix {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : List Bool :=
  [false, false] ++ ((List.range (stateBits State)).map (stateCode (some tm.q₀)).testBit) ++
    [false, false, true]

private noncomputable def startBits {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n S : ℕ) : List Bool :=
  startPrefix tm ++ List.replicate (configBits k State n S - (startPrefix tm).length) false

private def acceptBits (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) : List Bool :=
  [false, true] ++ List.replicate (configBits k State n S - 2) false

private theorem one_le_inputPosBits (n : ℕ) : 1 ≤ inputPosBits n := by
  have h := le_two_pow_inputPosBits n
  by_contra hlt
  have h0 : inputPosBits n = 0 := by omega
  rw [h0] at h
  omega

private theorem eq_ofFn_of_prefix {k : ℕ} {State : Type} [Fintype State] (n S : ℕ)
    (pfx : List Bool) (F : Fields k (windowBits S) (stateBits State) (inputPosBits n))
    (hcb : pfx.length ≤ configBits k State n S)
    (hslot : ∀ s : Slot k (windowBits S) (stateBits State) (inputPosBits n),
      pfx.getD (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val false =
        encode F s) :
    pfx ++ List.replicate (configBits k State n S - pfx.length) false =
      List.ofFn (encodeFin F) := by
  have hlen : (pfx ++ List.replicate (configBits k State n S - pfx.length) false).length =
      slotCount k (windowBits S) (stateBits State) (inputPosBits n) := by
    unfold configBits at hcb ⊢
    simp only [List.length_append, List.length_replicate]; omega
  refine List.ext_getElem (by simpa only [List.length_ofFn] using hlen) fun i hi _ => ?_
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hi, List.getD_append_replicate]
  let j : Fin (slotCount k (windowBits S) (stateBits State) (inputPosBits n)) := ⟨i, hlen ▸ hi⟩
  simpa only [Equiv.apply_symm_apply, encodeFin, Function.comp_apply] using
    hslot ((slotEquiv k (windowBits S) (stateBits State) (inputPosBits n)).symm j)

private theorem getD_startBits_slot {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n S : ℕ)
    (s : Slot k (windowBits S) (stateBits State) (inputPosBits n)) :
    (startPrefix tm).getD
        (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val false =
      encode (startFields tm : Fields k (windowBits S) (stateBits State) (inputPosBits n)) s := by
  have hbin1 := one_le_inputPosBits n
  have hp0 : ([false, false] ++ (List.range (stateBits State)).map
      (stateCode (some tm.q₀)).testBit).length = 2 + stateBits State := by
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]
  have hpfx : (startPrefix tm).length = 2 + stateBits State + 3 := by
    simp [startPrefix, List.length_append]; omega
  have hst : ((stateCode (some tm.q₀) : ℕ) : Fin (2 ^ stateBits State)).val =
      stateCode (some tm.q₀) :=
    Nat.mod_eq_of_lt ((stateCode_lt _).trans_le (card_le_two_pow_stateBits State))
  cases s with
  | mode e =>
    fin_cases e <;> simp only [startPrefix, encode, startFields, slotEquiv_mode_val, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] <;> decide
  | state e =>
    have he := e.isLt
    rw [startPrefix, List.getD_eq_getElem?_getD, slotEquiv_state_val,
      List.getElem?_append_left (by rw [hp0]; omega),
      List.getElem?_append_right (by simp)]
    simp [encode, startFields, equivFin_symm_apply, hst, he]
  | out e =>
    rw [startPrefix, List.getD_eq_getElem?_getD, slotEquiv_out_val,
      List.getElem?_append_right (by rw [hp0]; omega), hp0,
      show 2 + stateBits State + e.val - (2 + stateBits State) = e.val by omega]
    fin_cases e <;> simp only [encode, startFields, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;> decide
  | pos e =>
    have hmod : 1 % 2 ^ inputPosBits n = 1 :=
      Nat.mod_eq_of_lt (by have := le_two_pow_inputPosBits n; omega)
    rcases hv : e.val with _ | m
    · rw [startPrefix, List.getD_eq_getElem?_getD, slotEquiv_pos_val, hv, Nat.add_zero,
        List.getElem?_append_right (by rw [hp0]; omega), hp0,
        show 2 + stateBits State + 2 - (2 + stateBits State) = 2 by omega]
      simp [encode, startFields, equivFin_symm_apply, hv, hmod]
    · rw [List.getD_eq_default _ _ (by simp [hpfx, slotEquiv_pos_val, hv]; omega)]
      simp [encode, startFields, equivFin_symm_apply, hv, hmod, Nat.testBit_succ]
  | cnt e =>
    rw [List.getD_eq_default _ _ (by simp [hpfx, slotEquiv_cnt_val]; omega)]
    simp [encode, startFields, equivFin_symm_apply]
  | ptr t e =>
    rw [List.getD_eq_default _ _ (by simp [hpfx, slotEquiv_ptr_val]; omega)]
    simp [encode, startFields, equivFin_symm_apply]
  | cell t c e =>
    rw [List.getD_eq_default _ _ (by simp [hpfx, slotEquiv_cell_val]; omega)]
    simp only [encode, startFields]; fin_cases e <;> decide

private theorem getElem_startBits_eq {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n S : ℕ) :
    startBits tm n S = List.ofFn
      (encodeFin (startFields tm :
        Fields k (windowBits S) (stateBits State) (inputPosBits n))) :=
  eq_ofFn_of_prefix n S (startPrefix tm) (startFields tm) (by
    have hbin1 := one_le_inputPosBits n
    unfold configBits slotCount
    simp [startPrefix, List.length_append]
    omega) (getD_startBits_slot tm n S)

private theorem getD_acceptBits_slot (k : ℕ) (State : Type) [Fintype State] (n S : ℕ)
    (s : Slot k (windowBits S) (stateBits State) (inputPosBits n)) :
    ([false, true] : List Bool).getD
        (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val false =
      encode (acceptFields : Fields k (windowBits S) (stateBits State) (inputPosBits n)) s := by
  cases s with
  | mode e =>
    fin_cases e <;> simp only [encode, acceptFields, acceptCtrl, slotEquiv_mode_val, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] <;> decide
  | state e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_state_val])]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | out e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_out_val]; omega)]
    simp only [encode, acceptFields, acceptCtrl]; fin_cases e <;> decide
  | pos e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_pos_val]; omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | cnt e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_cnt_val]; omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | ptr t e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_ptr_val]; omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | cell t c e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_cell_val]; omega)]
    simp only [encode, acceptFields, acceptCtrl]; fin_cases e <;> decide

private theorem getElem_acceptBits_eq (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) :
    acceptBits k State n S = List.ofFn
      (encodeFin (acceptFields :
        Fields k (windowBits S) (stateBits State) (inputPosBits n))) :=
  eq_ofFn_of_prefix n S [false, true] acceptFields
    (by unfold configBits slotCount; simp; omega) (getD_acceptBits_slot k State n S)

/-- Start-to-accept `MatrixPower.Instance ConfigIndex` for `tm` at `(w, S)`. -/
noncomputable def configInstance {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) : MatrixPower.Instance ConfigIndex :=
  ⟨ι, startBits tm ι.1.length ι.2, acceptBits k State ι.1.length ι.2⟩

/-- Index of `configInstance tm ι`. -/
theorem configInstance_index {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) : (configInstance tm ι).index = ι := by rfl

/-- `configInstance tm` is polynomial-time computable from `ConfigIndex`. -/
theorem configInstance_pt {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (configInstance tm) encConfigIndex
      (encInstance ConfigIndex encConfigIndex) := by
  have hdim := computableInPolyTime_configBits k State
  have hstart : ComputableInPolyTime (fun ι : ConfigIndex => startBits tm ι.1.length ι.2)
      encConfigIndex encBits := by
    have hconst : ComputableInPolyTime (fun _ : ConfigIndex => startPrefix tm)
        encConfigIndex encBits := ComputableInPolyTime.const _
    polytime [startBits]
  have hacc : ComputableInPolyTime (fun ι : ConfigIndex => acceptBits k State ι.1.length ι.2)
      encConfigIndex encBits := by
    polytime [acceptBits]
  polytime [configInstance]

/-- `configInstance tm (w, S)` holds iff `tm` accepts `w` within work space `S`. -/
theorem configInstance_holds_iff {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {w : List Bool} {S : ℕ}
    (hs : tm.toMultiTapeNTM.RunsInSpace w S) :
    (configInstance tm (w, S)).Holds (configFamily tm) ↔ tm.toMultiTapeNTM.Accepts w := by
  have hrow := getElem_startBits_eq tm w.length S
  have hcol := getElem_acceptBits_eq k State w.length S
  have hrl : (startBits tm w.length S).length = configBits k State w.length S := by
    rw [hrow, List.length_ofFn]; rfl
  have hcl : (acceptBits k State w.length S).length = configBits k State w.length S := by
    rw [hcol, List.length_ofFn]; rfl
  simp only [MatrixPower.Instance.Holds, configInstance, configFamily, hrl, hcl, true_and]
  rw [hrow, hcol]
  have hofRow : Cslib.BitString.ofList (configBits k State w.length S)
      (List.ofFn (encodeFin (startFields tm :
        Fields k (windowBits S) (stateBits State) (inputPosBits w.length)))) =
      encodeFin (startFields tm) := Cslib.BitString.ofList_ofFn _
  have hofCol : Cslib.BitString.ofList (configBits k State w.length S)
      (List.ofFn (encodeFin (acceptFields :
        Fields k (windowBits S) (stateBits State) (inputPosBits w.length)))) =
      encodeFin acceptFields := Cslib.BitString.ofList_ofFn _
  rw [hofRow, hofCol]
  exact stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace (R := ℕ) hs

end ConfigMatrix

/-! ### Stateless configuration-graph verifier and prover -/

section ConfigProtocol

private noncomputable def configReplyLimit {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) : ℕ :=
  (2 * configBits k State ι.1.length ι.2 + 3) * elemWidth (MatrixPower.modulus (configFamily tm) ι)

private noncomputable def configVerifier {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) : FunctionOracleComp Unit Bool :=
  withHistory (MatrixPower.wordVerifier (configFamily tm) (configInstance tm ι))
    (configReplyLimit tm ι)

private noncomputable def configAnswer {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) (w : List Bool) : List Bool :=
  let q := decHistQuery.decode w
  MatrixPower.honestReply (configFamily tm) (configInstance tm ι) q.1.reverse q.2

private theorem configReplyLimit_pt {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (configReplyLimit tm) encConfigIndex encUnary := by
  have hdim := computableInPolyTime_configBits k State
  have hmod : ComputableInPolyTime (fun ι : ConfigIndex => MatrixPower.modulus (configFamily tm) ι)
      encConfigIndex encNat :=
    ((MatrixPower.modulus_polyTime (configFamily tm) (configFamily_isPolyTime tm)).comp
      (configInstance_pt tm)).of_enc_eq fun _ => by
        dsimp only [Function.comp_apply, configInstance]
  have hew : ComputableInPolyTime
      (fun ι : ConfigIndex => elemWidth (MatrixPower.modulus (configFamily tm) ι))
      encConfigIndex encUnary := elemWidth_pt hmod
  have hcomb : ComputableInPolyTime (fun p : ℕ × ℕ => (2 * p.1 + 3) * p.2)
      (encProd encUnary encUnary) encUnary := by
    polytime
  exact hcomb.comp (hdim.prod hew)

private theorem isOraclePPTOn_configVerifier {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    IsOraclePPTOn encConfigIndex encBool (configVerifier tm) :=
  isOraclePPTOn_withHistory
    ((MatrixPower.isOraclePPTOn_wordVerifier (configFamily tm)
      (configFamily_isPolyTime tm)).preprocess (configInstance_pt tm))
    (configReplyLimit_pt tm)

private theorem isOraclePPTOn_configVerifier_repeat {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    IsOraclePPTOn (encProd encConfigIndex encUnary) encBool
      (fun p => sequentialRepeat p.2 (configVerifier tm p.1)) :=
  ((isOraclePPTOn_configVerifier tm).preprocess
    (ComputableInPolyTime.fst _ _)).sequentialRepeat_count (ComputableInPolyTime.snd _ _)

private theorem length_configAnswer_le {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : ConfigIndex) (w : List Bool) :
    (configAnswer tm ι w).length ≤ configReplyLimit tm ι :=
  MatrixPower.length_honestReply_le (configFamily tm) (configInstance tm ι) _ _

private theorem acceptProb_configVerifier_repeat_eq_one {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {w : List Bool} {S : ℕ}
    (hs : tm.toMultiTapeNTM.RunsInSpace w S) (hacc : tm.toMultiTapeNTM.Accepts w) (r : ℕ) :
    acceptProb (sequentialRepeat r (configVerifier tm (w, S)))
      (Complexity.Prover.stateless fun q => configAnswer tm (w, S) q.2) = 1 := by
  have h1 : acceptProb (configVerifier tm (w, S))
      (Complexity.Prover.stateless fun q => configAnswer tm (w, S) q.2) = 1 := by
    have hcap : ∀ h msg,
        (MatrixPower.honestReply (configFamily tm) (configInstance tm (w, S)) h msg).length ≤
          configReplyLimit tm (w, S) :=
      fun h msg => MatrixPower.length_honestReply_le (configFamily tm) (configInstance tm (w, S))
        h msg
    dsimp only [configVerifier, configAnswer]
    rw [acceptProb_withHistory_stateless _ _ _ hcap]
    exact MatrixPower.acceptProb_wordVerifier_honestReply (configFamily tm)
      (configInstance tm (w, S)) ((configInstance_holds_iff tm hs).mpr hacc)
  exact le_antisymm (PMF.coe_le_one _ _) (by
    simpa using le_acceptProb_sequentialRepeat (c := 1)
      (Complexity.Prover.stateless fun q => configAnswer tm (w, S) q.2)
      (fun _ => h1.ge) r)

private theorem acceptProb_configVerifier_repeat_le {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {w : List Bool} {S : ℕ}
    (hs : tm.toMultiTapeNTM.RunsInSpace w S) (hrej : ¬ tm.toMultiTapeNTM.Accepts w)
    (r : ℕ) (P : Complexity.Prover Unit) :
    acceptProb (sequentialRepeat r (configVerifier tm (w, S))) P ≤ (1 / 3 : ℝ≥0∞) ^ r := by
  have hq : (1 / 4 : ℝ≥0∞) ≤ 1 / 3 := by
    rw [one_div, one_div, ENNReal.inv_le_inv]
    norm_num
  have h1 : ∀ Q : Complexity.Prover Unit, acceptProb (configVerifier tm (w, S)) Q ≤ 1 / 3 :=
    fun Q =>
      (acceptProb_withHistory_le _ _ (fun Q' =>
        MatrixPower.acceptProb_wordVerifier_le_quarter (configFamily tm)
          (configInstance tm (w, S)) (configFamily_rowSum tm (w, S))
          (fun h => hrej ((configInstance_holds_iff tm hs).mp h)) Q') Q).trans hq
  exact acceptProb_sequentialRepeat_le h1 r P

private theorem two_pow_configBits_le (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) :
    2 ^ configBits k State n S ≤
      2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * S) * (n + 1) := by
  have hcb := configBits_le k State n S
  have hlog : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
  calc 2 ^ configBits k State n S
      ≤ 2 ^ ((48 * k + 16) * S + Nat.log2 (n + 2) + stateBits State + (30 * k + 15)) :=
        Nat.pow_le_pow_right (by decide) hcb
    _ = 2 ^ (stateBits State + (30 * k + 15)) * 2 ^ ((48 * k + 16) * S) *
          2 ^ Nat.log2 (n + 2) := by
        simp only [pow_add]; ring
    _ ≤ 2 ^ (stateBits State + (30 * k + 15)) * 2 ^ ((48 * k + 16) * S) * (2 * (n + 1)) :=
        Nat.mul_le_mul_left _ (hlog.trans (by omega))
    _ = 2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * S) * (n + 1) := by
        rw [pow_succ]; ring

end ConfigProtocol

/-! ### `ComputableInOWithOutput` composition and total prover time bounds -/

section RuntimeComposition

/- Domain-general `MultiTapeTM`/`BigO` helpers kept here to avoid hub rebuild churn; candidate
for future extraction to `Computability.Machines.Turing.MultiTape.Complexity.BigO`. -/

/-- Upgrade a `ComputableInO` unary bound with output `f a ≤ B a` to `ComputableInOWithOutput`. -/
theorem computableInO_unary_of_bigO {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} {B : α → ℕ} {d : ℕ}
    (hf : ComputableInO f enc encUnary (fun a => (B a + 1) ^ d) (fun a => (B a + 1) ^ d))
    (hle : ∀ a, f a ≤ B a) :
    ComputableInOWithOutput f enc encUnary
      (fun a => (B a + 1) ^ max d 1) (fun a => (B a + 1) ^ max d 1) := by
  obtain ⟨c, hc⟩ := hf
  have hmono : ComputableInO f enc encUnary
      (fun a => (B a + 1) ^ max d 1) (fun a => (B a + 1) ^ max d 1) :=
    ⟨c, hc.mono
      (fun a => Nat.mul_le_mul_left c (Nat.add_le_add_right
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)) 1))
      (fun a => Nat.mul_le_mul_left c (Nat.add_le_add_right
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)) 1))⟩
  refine hmono.with_output_bound ⟨1, fun a => ?_⟩
  have h1 : B a + 1 ≤ (B a + 1) ^ max d 1 := Nat.le_self_pow (by omega) _
  have hfa := hle a
  enc_len [h1, hfa]

/-- Affine unary scaling `a ↦ c * (s a + 1)` with `ComputableInOWithOutput`. -/
theorem computableInO_affine_unary {α : Type} {enc : α ↪ List Bool}
    {s : α → ℕ} {d : ℕ} (c : ℕ)
    (hs : ComputableInO s enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ d) (fun a => ((enc a).length + s a + 1) ^ d)) :
    ∃ D : ℕ, ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ D) (fun a => ((enc a).length + s a + 1) ^ D) := by
  have hsO := computableInO_unary_of_bigO (B := fun a => (enc a).length + s a) hs
    (fun a => Nat.le_add_left _ _)
  have haff_pt : ComputableInPolyTime (fun n : ℕ => c * (n + 1)) encUnary encUnary := by
    polytime
  obtain ⟨d1, haffO⟩ := haff_pt.exists_computableInO_pow
  set D := max d 1 + d1
  have hstep (a : α) :
      ((enc a).length + s a + 1) ^ max d 1 + ((encUnary (s a)).length + 1) ^ d1 ≤
        2 * (((enc a).length + s a + 1) ^ D + 1) := by
    have hA : ((enc a).length + s a + 1) ^ max d 1 ≤ ((enc a).length + s a + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
    have hB : ((encUnary (s a)).length + 1) ^ d1 ≤ ((enc a).length + s a + 1) ^ D := by
      simp only [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_left (by omega) d1).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))
    omega
  exact ⟨D, (haffO.comp hsO).mono 2 hstep hstep⟩

/-- Convert `ComputableInPolyTime f enc encUnary` to a `((B a + 1) ^ d)` `ComputableInO` bound. -/
theorem computableInO_of_polyTime_bound {α : Type} {enc : α ↪ List Bool}
    {f B : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hB : ∀ a, (enc a).length ≤ B a) :
    ∃ d, ComputableInO f enc encUnary (fun a => (B a + 1) ^ d) (fun a => (B a + 1) ^ d) := by
  obtain ⟨d, hfO⟩ := hf.exists_computableInO_pow
  have hstep (a : α) : ((enc a).length + 1) ^ d ≤ 1 * ((B a + 1) ^ d + 1) := by
    have hp := Nat.pow_le_pow_left (by have := hB a; omega : (enc a).length + 1 ≤ B a + 1) d
    omega
  exact ⟨d, (hfO.mono 1 hstep hstep).computableInO⟩

private theorem length_encProd_encConfigIndex_le {α β : Type} (enc : α ↪ List Bool)
    (encB : β ↪ List Bool) (c : ℕ) (s : α → ℕ) (x : α × β) :
    (encProd encConfigIndex encB ((enc x.1, c * (s x.1 + 1)), x.2)).length + 1 ≤
      (16 + 4 * c) * ((encProd enc encB x).length + s x.1 + 1) := by
  simp only [encConfigIndex, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  nlinarith

private theorem computableInOWithOutput_configArg {α β : Type} (enc : α ↪ List Bool)
    (encB : β ↪ List Bool) {s : α → ℕ} (c dS : ℕ)
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS)) :
    ComputableInOWithOutput (fun x : α × β => ((enc x.1, c * (s x.1 + 1)), x.2))
      (encProd enc encB) (encProd encConfigIndex encB)
      (fun x => 3 * (encProd enc encB x).length + ((enc x.1).length + s x.1 + 1) ^ dS)
      (fun x => 3 * (encProd enc encB x).length + ((enc x.1).length + s x.1 + 1) ^ dS) :=
  ((((ComputableInOWithOutput.of_eq (f := enc) (encIn := enc) (encMid := encBits)
    fun _ => rfl).comp_linear (ComputableInOWithOutput.fst enc encB)).prod
    (hSO.comp (ComputableInOWithOutput.fst enc encB))).prod
    (ComputableInOWithOutput.snd enc encB)).weaken
    (BigOLe.of_le fun _ => by omega) (BigOLe.of_le fun _ => by omega)

/-- Compose a `2 ^ (Df * configBits ...) * poly(|encR (prep q)|)` native runtime bound through
`prep : ConfigIndex × β → R` and `q := ((enc a, c * (s a + 1)), b)`. -/
theorem computableInO_configExp_comp {α β R Out : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {encR : R ↪ List Bool} {encOut : Out ↪ List Bool}
    (k : ℕ) (State : Type) [Fintype State]
    {s : α → ℕ} {c dS Cf Df : ℕ}
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS))
    {prep : ConfigIndex × β → R} {fn : R → Out} {dimFn : R → ℕ}
    (hprep_pt : ComputableInPolyTime prep (encProd encConfigIndex encB) encR)
    (hdimEq : ∀ (w : List Bool) (S : ℕ) (b : β),
      dimFn (prep ((w, S), b)) = configBits k State w.length S)
    (hfO : ComputableInOWithOutput fn encR encOut
      (fun r => Cf * 2 ^ (Df * dimFn r) * ((encR r).length + 1) ^ Df)
      (fun r => Cf * 2 ^ (Df * dimFn r) * ((encR r).length + 1) ^ Df)) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : α × β => fn (prep ((enc x.1, c * (s x.1 + 1)), x.2)))
      (encProd enc encB) encOut
      (fun x => 2 ^ (D * s x.1) * ((encProd enc encB x).length + 1) ^ D)
      (fun x => 2 ^ (D * s x.1) * ((encProd enc encB x).length + 1) ^ D) := by
  let E := encProd enc encB
  let arg (x : α × β) := ((enc x.1, c * (s x.1 + 1)), x.2)
  have h0O := computableInOWithOutput_configArg enc encB c dS hSO
  obtain ⟨dp, hprepO⟩ := hprep_pt.exists_computableInO_pow
  obtain ⟨cL, hL⟩ := hprepO.length_le
  let D1 := max (dS + 1) (max dp (Df + dp * Df))
  let D := D1 + Df * (48 * k + 16) * c
  let X (x : α × β) := (E x).length + s x.1 + 1
  let G (x : α × β) := 2 ^ (D * s x.1) * ((E x).length + 1) ^ D
  have hXD {e} (he : e ≤ D1) (x : α × β) : X x ^ e ≤ 2 ^ (D1 * s x.1) * ((E x).length + 1) ^ D :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) he).trans ((add_add_one_pow_le_two_pow_mul _ _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))))
  have hX {e} (he : e ≤ D1) : (fun x => X x ^ e) ≼ G := BigOLe.of_le fun x =>
    (hXD he x).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
  let A := 2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * c)
  let Kr := cL * (16 + 4 * c) ^ dp + cL + 1
  have hmain : (fun x => Cf * 2 ^ (Df * dimFn (prep (arg x))) *
      ((encR (prep (arg x))).length + 1) ^ Df) ≼ G := by
    refine (BigOLe.of_le fun x => ?_).trans ((BigOLe.refl G).const_mul (Cf * A ^ Df * Kr ^ Df))
    have hR : (encR (prep (arg x))).length + 1 ≤ Kr * X x ^ dp := by
      have h1 : 1 ≤ X x ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlp := hL (arg x)
      have hp := (Nat.pow_le_pow_left
        (length_encProd_encConfigIndex_le enc encB c s x) dp).trans_eq (Nat.mul_pow ..)
      dsimp only [Kr, X, E, arg] at hlp h1 ⊢
      nlinarith
    have hcb : 2 ^ dimFn (prep (arg x)) ≤ A * 2 ^ ((48 * k + 16) * c * s x.1) * X x :=
      (le_of_eq (by rw [hdimEq])).trans
        ((two_pow_configBits_le k State (enc x.1).length (c * (s x.1 + 1))).trans
          ((Nat.mul_le_mul_left _ (Nat.add_le_add_right ((length_le_encProd_left enc encB x).trans
            (Nat.le_add_right _ (s x.1))) 1)).trans_eq (by
            simp only [A, X, E, pow_add]
            ring)))
    rw [Nat.mul_comm Df _, pow_mul]
    have hbd := Nat.mul_le_mul_left (Cf * A ^ Df * Kr ^ Df) (Nat.mul_le_mul_left
      (2 ^ (Df * (48 * k + 16) * c * s x.1)) (hXD (e := Df + dp * Df) (by omega) x))
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left Cf (Nat.pow_le_pow_left hcb Df))
      (Nat.pow_le_pow_left hR Df)).trans ((le_of_eq (by
        simp only [Nat.mul_pow, ← pow_mul, pow_add]
        ring)).trans (hbd.trans_eq (by
        simp only [G, D, Nat.add_mul, pow_add]
        ring)))
  have hdom : (fun x => 3 * (E x).length + ((enc x.1).length + s x.1 + 1) ^ dS +
      (((encProd encConfigIndex encB (arg x)).length + 1) ^ dp +
      Cf * 2 ^ (Df * dimFn (prep (arg x))) * ((encR (prep (arg x))).length + 1) ^ Df)) ≼ G := by
    have h1 : (fun x => (E x).length) ≼ G := (BigOLe.of_le fun x =>
      ((Nat.le_add_right _ _).trans (Nat.le_succ _)).trans_eq (pow_one _).symm).trans
      (hX (by omega))
    have h2 : (fun x => ((enc x.1).length + s x.1 + 1) ^ dS) ≼ G := (BigOLe.of_le fun x =>
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (length_le_encProd_left enc encB x) _) _) dS).trans (hX (by omega))
    have h3 : (fun x => ((encProd encConfigIndex encB (arg x)).length + 1) ^ dp) ≼ G :=
      (BigOLe.of_le fun x => (Nat.pow_le_pow_left
        (length_encProd_encConfigIndex_le enc encB c s x) dp).trans_eq (Nat.mul_pow ..)).trans
        ((hX (by omega)).const_mul ((16 + 4 * c) ^ dp))
    bigO
  exact ⟨D, ((hfO.comp hprepO).comp h0O).weaken hdom hdom⟩

/-- Compose a poly-time `f : Instance ConfigIndex × β → Out` with `((enc a, c * (s a + 1)), b)`. -/
theorem computableInO_configPoly_comp {α β Out : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {encOut : Out ↪ List Bool} {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {s : α → ℕ} {c dS : ℕ}
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS))
    {f : MatrixPower.Instance ConfigIndex × β → Out}
    (hf : ComputableInPolyTime f (encProd (encInstance ConfigIndex encConfigIndex) encB) encOut) :
    ∃ Dv : ℕ, ComputableInOWithOutput
      (fun x : α × β => f (configInstance tm (enc x.1, c * (s x.1 + 1)), x.2))
      (encProd enc encB) encOut
      (fun x => ((encProd enc encB x).length + s x.1 + 1) ^ Dv)
      (fun x => ((encProd enc encB x).length + s x.1 + 1) ^ Dv) := by
  let E := encProd enc encB
  have h0O := computableInOWithOutput_configArg enc encB c dS hSO
  have hraw_pt : ComputableInPolyTime
      (fun q : ConfigIndex × β => f (configInstance tm q.1, q.2))
      (encProd encConfigIndex encB) encOut :=
    hf.comp (((configInstance_pt tm).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  obtain ⟨dv, hrvO⟩ := hraw_pt.exists_computableInO_pow
  set Dv := max (max dS 1) dv
  let X (x : α × β) := (E x).length + s x.1 + 1
  refine ⟨Dv, (hrvO.comp h0O).mono (4 + (16 + 4 * c) ^ dv) ?_ ?_⟩ <;> exact fun x => by
    have hX1 : (E x).length ≤ X x ^ Dv :=
      (Nat.le_trans (Nat.le_add_right _ (s x.1)) (Nat.le_succ _)).trans
        (Nat.le_self_pow (by omega : Dv ≠ 0) _)
    have hX2 : ((enc x.1).length + s x.1 + 1) ^ dS ≤ X x ^ Dv :=
      (Nat.pow_le_pow_left (by
        have := length_le_encProd_left enc encB x
        dsimp only [E, X]
        omega) dS).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hX3 : ((encProd encConfigIndex encB ((enc x.1, c * (s x.1 + 1)), x.2)).length + 1) ^ dv ≤
        (16 + 4 * c) ^ dv * X x ^ Dv :=
      (Nat.pow_le_pow_left (length_encProd_encConfigIndex_le enc encB c s x) dv).trans
        ((Nat.mul_pow ..).trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    dsimp only [Function.comp_apply, encConfigIndex, E, X] at hX1 hX2 hX3 ⊢
    calc _ ≤ (4 + (16 + 4 * c) ^ dv) * ((encProd enc encB x).length + s x.1 + 1) ^ Dv := by
          rw [Nat.add_mul]
          omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem computableInO_configAnswer_comp {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    {s : α → ℕ} {c dS : ℕ}
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS)) :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p : α × List Bool => configAnswer tm (enc p.1, c * (s p.1 + 1)) p.2)
      (encProd enc encBits) encBits
      (fun p => C * 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D) := by
  let prep : ConfigIndex × List Bool → MatrixPower.Instance ConfigIndex × (History × List Bool) :=
    fun q => let r := decHistQuery.decode q.2; (configInstance tm q.1, r.1.reverse, r.2)
  have hdec :=
    decHistQuery.computableInPolyTime.comp (ComputableInPolyTime.snd encConfigIndex encBits)
  have _ := (ComputableInPolyTime.fst (encList (encProd encBits encBits)) encBits).comp hdec
  have _ := (ComputableInPolyTime.snd (encList (encProd encBits encBits)) encBits).comp hdec
  have _ := (configInstance_pt tm).comp (ComputableInPolyTime.fst encConfigIndex encBits)
  have hprep_pt : ComputableInPolyTime prep (encProd encConfigIndex encBits)
      (encReplyInput (encInstance ConfigIndex encConfigIndex)) := by polytime [prep]
  obtain ⟨Cf, Df, hfO⟩ := MatrixPower.exists_computableInO_honestReply (configFamily tm)
    (configFamily_isPolyTime tm)
  obtain ⟨D, hD⟩ := computableInO_configExp_comp k State hSO hprep_pt (fun _ _ _ => rfl) hfO
  refine ⟨1, D, ?_⟩
  simpa only [one_mul, prep, configAnswer] using hD

private theorem totalProverTime_bound {α : Type} {enc : α ↪ List Bool}
    {s r tV : α → ℕ} {CV DV C D : ℕ}
    (htV : ∀ a, tV a ≤ CV * ((enc a).length + s a + r a + 1) ^ DV) :
    ∃ C_tot D_tot : ℕ, ∀ a (msg : List Bool), msg.length ≤ tV a →
      tV a * (C * 2 ^ (D * s a) * ((encProd enc encBits (a, msg)).length + 1) ^ D) ≤
        C_tot * 2 ^ (D_tot * (s a + Nat.log2 ((enc a).length + 2))) * (r a + 1) ^ D_tot := by
  let K := 2 + CV
  let E := max 1 DV
  let E_tot := E + D * E
  let D_tot := D + E_tot
  let C_tot := CV * C * (K + 1) ^ D * 2 ^ E_tot
  refine ⟨C_tot, D_tot, fun a msg hmsg => ?_⟩
  have hB : (enc a).length + s a + r a + 1 ≤ 2 ^ s a * ((enc a).length + 1) * (r a + 1) := by
    have h1 := add_add_one_pow_le_two_pow_mul (enc a).length (s a) 1
    simp only [pow_one, one_mul] at h1
    nlinarith [Nat.one_le_two_pow (n := s a)]
  have htV' : tV a ≤ CV * ((enc a).length + s a + r a + 1) ^ E :=
    (htV a).trans (Nat.mul_le_mul_left CV
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  have h1E : (enc a).length + s a + r a + 1 ≤ ((enc a).length + s a + r a + 1) ^ E :=
    Nat.le_self_pow (by omega : E ≠ 0) _
  have hlen : (encProd enc encBits (a, msg)).length + 1 ≤
      (K + 1) * ((enc a).length + s a + r a + 1) ^ E := by
    simp only [length_encProd, encBits_apply]
    dsimp only [K]; nlinarith
  have hpowB : ((enc a).length + s a + r a + 1) ^ E_tot ≤
      2 ^ (E_tot * s a) * (2 ^ E_tot * 2 ^ (E_tot * Nat.log2 ((enc a).length + 2))) *
        (r a + 1) ^ E_tot := by
    calc ((enc a).length + s a + r a + 1) ^ E_tot
        ≤ (2 ^ s a * ((enc a).length + 1) * (r a + 1)) ^ E_tot := Nat.pow_le_pow_left hB E_tot
      _ = 2 ^ (E_tot * s a) * ((enc a).length + 1) ^ E_tot * (r a + 1) ^ E_tot := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, Nat.mul_comm (s a) E_tot]
      _ ≤ 2 ^ (E_tot * s a) * (2 ^ E_tot * 2 ^ (E_tot * Nat.log2 ((enc a).length + 2))) *
            (r a + 1) ^ E_tot :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (add_one_pow_le_two_pow_log2 _ _))
  calc tV a * (C * 2 ^ (D * s a) * ((encProd enc encBits (a, msg)).length + 1) ^ D)
      ≤ (CV * ((enc a).length + s a + r a + 1) ^ E) *
          (C * 2 ^ (D * s a) * ((K + 1) * ((enc a).length + s a + r a + 1) ^ E) ^ D) :=
        Nat.mul_le_mul htV' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen D))
    _ = (CV * C * (K + 1) ^ D) * 2 ^ (D * s a) * ((enc a).length + s a + r a + 1) ^ E_tot := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm E D]
        simp only [E_tot, pow_add]; ring
    _ ≤ (CV * C * (K + 1) ^ D) * 2 ^ (D * s a) *
          (2 ^ (E_tot * s a) * (2 ^ E_tot * 2 ^ (E_tot * Nat.log2 ((enc a).length + 2))) *
            (r a + 1) ^ E_tot) := Nat.mul_le_mul_left _ hpowB
    _ = C_tot * (2 ^ (D_tot * s a) * 2 ^ (E_tot * Nat.log2 ((enc a).length + 2))) *
          (r a + 1) ^ E_tot := by
        dsimp only [C_tot, D_tot]; rw [Nat.add_mul, pow_add]; ring
    _ ≤ C_tot * (2 ^ (D_tot * s a) * 2 ^ (D_tot * Nat.log2 ((enc a).length + 2))) *
          (r a + 1) ^ D_tot :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))
    _ = C_tot * 2 ^ (D_tot * (s a + Nat.log2 ((enc a).length + 2))) * (r a + 1) ^ D_tot := by
        rw [Nat.mul_add, pow_add 2]

private theorem exists_computableInO_configReplyLimit {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    {s : α → ℕ} {c dS : ℕ}
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS)) :
    ∃ DL : ℕ, ComputableInOWithOutput (fun a => configReplyLimit tm (enc a, c * (s a + 1)))
      enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ DL)
      (fun a => ((enc a).length + s a + 1) ^ DL) := by
  have hid : ComputableInOWithOutput (fun a : α => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    ComputableInOWithOutput.of_eq fun _ => rfl
  obtain ⟨dl, hlimO⟩ := (configReplyLimit_pt tm).exists_computableInO_pow
  let DL := max dS (max dl 1)
  have hstep (a : α) :
      ((enc a).length + ((enc a).length + s a + 1) ^ dS) +
          ((encConfigIndex (enc a, c * (s a + 1))).length + 1) ^ dl ≤
        (2 + (2 + c) ^ dl) * (((enc a).length + s a + 1) ^ DL + 1) := by
    have ha : (enc a).length ≤ ((enc a).length + s a + 1) ^ DL :=
      (by omega : (enc a).length ≤ (enc a).length + s a + 1).trans
        (Nat.le_self_pow (by omega : DL ≠ 0) _)
    have hs : ((enc a).length + s a + 1) ^ dS ≤ ((enc a).length + s a + 1) ^ DL :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hcl : (encConfigIndex (enc a, c * (s a + 1))).length + 1 ≤
        (2 + c) * ((enc a).length + s a + 1) := by
      simp only [encConfigIndex, length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate]
      nlinarith
    have hl : ((encConfigIndex (enc a, c * (s a + 1))).length + 1) ^ dl ≤
        (2 + c) ^ dl * ((enc a).length + s a + 1) ^ DL :=
      (Nat.pow_le_pow_left hcl dl).trans <| (Nat.mul_pow ..).trans_le <|
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    calc ((enc a).length + ((enc a).length + s a + 1) ^ dS) +
            ((encConfigIndex (enc a, c * (s a + 1))).length + 1) ^ dl
        ≤ 2 * ((enc a).length + s a + 1) ^ DL + (2 + c) ^ dl * ((enc a).length + s a + 1) ^ DL := by
          omega
      _ = (2 + (2 + c) ^ dl) * ((enc a).length + s a + 1) ^ DL := by rw [Nat.add_mul]
      _ ≤ (2 + (2 + c) ^ dl) * (((enc a).length + s a + 1) ^ DL + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact ⟨DL, (hlimO.comp (hid.prod hSO)).mono (2 + (2 + c) ^ dl) hstep hstep⟩

private theorem exists_computesOracleInTimeOn_configVerifier_comp {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    {s r : α → ℕ} {c dS dR : ℕ}
    (hSO : ComputableInOWithOutput (fun a => c * (s a + 1)) enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ dS) (fun a => ((enc a).length + s a + 1) ^ dS))
    (hRO : ComputableInOWithOutput r enc encUnary
      (fun a => ((enc a).length + s a + r a + 1) ^ dR)
      (fun a => ((enc a).length + s a + r a + 1) ^ dR)) :
    ∃ (tV : α → ℕ) (CV DV : ℕ),
      ComputesOracleInTimeOn enc encBool tV
        (fun a => sequentialRepeat (r a) (configVerifier tm (enc a, c * (s a + 1)))) ∧
      ∀ a, tV a ≤ CV * ((enc a).length + s a + r a + 1) ^ DV := by
  have hid : ComputableInOWithOutput (fun a : α => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    ComputableInOWithOutput.of_eq fun _ => rfl
  obtain ⟨cp, hprepTS, -⟩ := (hid.prod hSO).prod hRO
  obtain ⟨tC, htC_poly, htC_comp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
      (isOraclePPTOn_configVerifier_repeat tm)
  obtain ⟨cC, dC, hcC⟩ := htC_poly.exists_le
  let K := 4 + 2 * c
  let DV := max (max dS dR) (max dC 1)
  let CV := 2 * cp * 4 + cC * K ^ DV + 4
  refine ⟨_, CV, DV, htC_comp.preprocess hprepTS, fun a => ?_⟩
  have hB : (enc a).length + ((enc a).length + s a + 1) ^ dS +
      ((enc a).length + s a + r a + 1) ^ dR + 1 ≤ 4 * ((enc a).length + s a + r a + 1) ^ DV := by
    have ha : (enc a).length + 1 ≤ ((enc a).length + s a + r a + 1) ^ DV :=
      (by omega : (enc a).length + 1 ≤ _).trans (Nat.le_self_pow (by omega : DV ≠ 0) _)
    have hb : ((enc a).length + s a + 1) ^ dS ≤ ((enc a).length + s a + r a + 1) ^ DV :=
      (Nat.pow_le_pow_left (by omega) dS).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hc : ((enc a).length + s a + r a + 1) ^ dR ≤ ((enc a).length + s a + r a + 1) ^ DV :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    omega
  have hcl : (encProd encConfigIndex encUnary ((enc a, c * (s a + 1)), r a)).length + 1 ≤
      K * ((enc a).length + s a + r a + 1) := by
    simp only [encConfigIndex, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, K]
    nlinarith
  have h2 := (hcC _).trans (mul_pow_comp_le hcl (by omega) (by omega : dC ≤ DV))
  have hpos : 1 ≤ ((enc a).length + s a + r a + 1) ^ DV := Nat.one_le_pow _ _ (Nat.succ_pos _)
  dsimp only [CV]
  nlinarith

end RuntimeComposition

/-! ### `poly(n, s)`-verifier-time interactive proof step for `DSPACE(s)` (after GKR §4.1–§4.2) -/

/-- **Doubly-efficient interactive proof step for bounded deterministic space with sequential
amplification and stateless honest prover (after GKR §4.1–§4.2, input-indexed form)**:
an intermediate `poly(|enc a|, s a, r a)`-verifier-time step (not the full GKR Theorem 4.4
`n · poly(s)` verifier-time or `O(s)`-workspace statement; see module docstring for resource scope).
Every problem `A` decided by a deterministic multi-tape machine in work space `O(s a)` (where `s`
is unary-computable in `poly(|enc a|, s a)` time and `r` in `poly(|enc a|, s a, r a)` time) has a
perfectly complete interactive proof with:
* verifier time `poly(|enc a|, s a, r a)` (`ComputesOracleInTimeOn`),
* reply-length bound `limit` computable in `poly(|enc a|, s a)` time,
* deterministic stateless honest prover (`Prover.stateless fun q => answer a q.2`) with per-message
  runtime `C * 2 ^ (D * s a) * (|encProd enc encBits (a, msg)| + 1) ^ D`
  (`ComputableInOWithOutput`) and
  total prover work across all `≤ tV a` queries bounded by
  `C_tot * 2 ^ (D_tot * (s a + log₂(|enc a| + 2))) * (r a + 1) ^ D_tot`,
* exact completeness `1` on `a ∈ A`, and
* soundness error at most `(1 / 3) ^ r a` on `a ∉ A` against every unbounded stateful
  `Prover Unit`. -/
theorem exists_stateless_doublyEfficient_of_computableInSpace {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s r : α → ℕ}
    (hA : ∃ dec : α → Bool,
      ComputableInSpaceWithOutput dec enc encBool s ∧ ∀ a, a ∈ A ↔ dec a = true)
    (hs : ∃ d, ComputableInO s enc encUnary
      (fun a => ((enc a).length + s a + 1) ^ d) (fun a => ((enc a).length + s a + 1) ^ d))
    (hr : ∃ d, ComputableInO r enc encUnary
      (fun a => ((enc a).length + s a + r a + 1) ^ d)
      (fun a => ((enc a).length + s a + r a + 1) ^ d)) :
    ∃ (V : α → FunctionOracleComp Unit Bool)
        (answer : α → List Bool → List Bool)
        (limit : α → ℕ)
        (tV : α → ℕ) (CV DV DL C D C_tot D_tot : ℕ),
      ComputesOracleInTimeOn enc encBool tV V ∧
      (∀ a, tV a ≤ CV * ((enc a).length + s a + r a + 1) ^ DV) ∧
      ComputableInOWithOutput limit enc encUnary
        (fun a => ((enc a).length + s a + 1) ^ DL)
        (fun a => ((enc a).length + s a + 1) ^ DL) ∧
      (∀ a msg, (answer a msg).length ≤ limit a) ∧
      ComputableInOWithOutput (fun p : α × List Bool => answer p.1 p.2)
        (encProd enc encBits) encBits
        (fun p => C * 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D) ∧
      (∀ a msg, msg.length ≤ tV a →
        tV a * (C * 2 ^ (D * s a) * ((encProd enc encBits (a, msg)).length + 1) ^ D) ≤
          C_tot * 2 ^ (D_tot * (s a + Nat.log2 ((enc a).length + 2))) * (r a + 1) ^ D_tot) ∧
      (∀ a ∈ A, acceptProb (V a) (Complexity.Prover.stateless fun q => answer a q.2) = 1) ∧
      (∀ a ∉ A, ∀ P : Complexity.Prover Unit, acceptProb (V a) P ≤ (1 / 3 : ℝ≥0∞) ^ r a) := by
  obtain ⟨dec, ⟨t, c, ⟨k, State, hfin, tm, htm⟩, -⟩, hdec⟩ := hA
  let _ : Fintype State := Fintype.ofFinite State
  have hdecS := htm.decidesInSpace hdec
  obtain ⟨dS0, hs0⟩ := hs
  obtain ⟨dS, hSO⟩ := computableInO_affine_unary c hs0
  obtain ⟨dR0, hr0⟩ := hr
  have hRO := computableInO_unary_of_bigO (B := fun a => (enc a).length + s a + r a) hr0
    (fun a => Nat.le_add_left _ _)
  obtain ⟨tV, CV, DV, htV_comp, htV_le⟩ :=
    exists_computesOracleInTimeOn_configVerifier_comp tm hSO hRO
  obtain ⟨DL, hlimO⟩ := exists_computableInO_configReplyLimit tm hSO
  obtain ⟨C, D, hansO⟩ := computableInO_configAnswer_comp tm hSO
  obtain ⟨C_tot, D_tot, htot⟩ := totalProverTime_bound (enc := enc) (s := s) (r := r) (C := C)
    (D := D) htV_le
  refine ⟨fun a => sequentialRepeat (r a) (configVerifier tm (enc a, c * (s a + 1))),
    fun a => configAnswer tm (enc a, c * (s a + 1)),
    fun a => configReplyLimit tm (enc a, c * (s a + 1)),
    tV, CV, DV, DL, C, D, C_tot, D_tot,
    htV_comp, htV_le, hlimO, fun a w => length_configAnswer_le tm _ w, hansO, htot,
    fun a ha => acceptProb_configVerifier_repeat_eq_one tm (hdecS.1 a).1 ((hdecS.1 a).2.mp ha)
      (r a),
    fun a ha P => acceptProb_configVerifier_repeat_le tm (hdecS.1 a).1
      (fun h => ha ((hdecS.1 a).2.mpr h)) (r a) P⟩

/-- **`IsOraclePPTOn` specialization for polynomial-time unary space and repetition bounds**:
a `poly(|enc a|, s, r)`-verifier-time step matching the stateless-prover interface of
`Cslib.Interactive.GKR.exists_statelessLineVerifier` while additionally certifying `2 ^ O(s a)`
per-message honest prover runtime via `ComputableInOWithOutput` (see module docstring for
resource scope). -/
theorem exists_stateless_doublyEfficient_of_computableInSpace_polyTime {α : Type}
    {enc : α ↪ List Bool} {A : Set α} {s r : α → ℕ}
    (hA : ∃ dec : α → Bool,
      ComputableInSpaceWithOutput dec enc encBool s ∧ ∀ a, a ∈ A ↔ dec a = true)
    (hs : ComputableInPolyTime s enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ∃ (V : α → FunctionOracleComp Unit Bool)
        (answer : α → List Bool → List Bool)
        (limit : α → ℕ),
      IsOraclePPTOn enc encBool V ∧
      ComputableInPolyTime limit enc encUnary ∧
      (∀ a msg, (answer a msg).length ≤ limit a) ∧
      (∃ D : ℕ, ComputableInOWithOutput (fun p : α × List Bool => answer p.1 p.2)
        (encProd enc encBits) encBits
        (fun p => 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D)
        (fun p => 2 ^ (D * s p.1) * ((encProd enc encBits p).length + 1) ^ D)) ∧
      (∀ a ∈ A, acceptProb (V a) (Complexity.Prover.stateless fun q => answer a q.2) = 1) ∧
      (∀ a ∉ A, ∀ P : Complexity.Prover Unit, acceptProb (V a) P ≤ (1 / 3 : ℝ≥0∞) ^ r a) := by
  obtain ⟨dS, hsB⟩ := computableInO_of_polyTime_bound hs (fun a => Nat.le_add_right _ _)
  obtain ⟨dR, hrB⟩ := computableInO_of_polyTime_bound hr
    (B := fun a => (enc a).length + s a + r a) (fun a => by omega)
  obtain ⟨V, answer, limit, tV, CV, DV, DL, C, D, _, _, htV, htV_le, hlimO, hlim, hans, _,
      hcomp, hsound⟩ :=
    exists_stateless_doublyEfficient_of_computableInSpace hA ⟨dS, hsB⟩ ⟨dR, hrB⟩
  have hs_len : PolyBounded (fun a => (enc a).length) s := by
    simpa only [encUnary_apply, List.length_replicate] using hs.polyBounded_length
  have hr_len : PolyBounded (fun a => (enc a).length) r := by
    simpa only [encUnary_apply, List.length_replicate] using hr.polyBounded_length
  have hPB_tV : PolyBounded (fun a => (enc a).length) tV :=
    (by growth_poly : PolyBounded (fun a => (enc a).length)
      (fun a => CV * ((enc a).length + s a + r a + 1) ^ DV)).mono htV_le
  have hPB_lim : PolyBounded (fun a => (enc a).length)
      (fun a => ((enc a).length + s a + 1) ^ DL) := by growth_poly
  have hans' := hans.mono C
    (fun _ => (mul_assoc C _ _).le.trans (Nat.mul_le_mul_left C (Nat.le_succ _)))
    (fun _ => (mul_assoc C _ _).le.trans (Nat.mul_le_mul_left C (Nat.le_succ _)))
  exact ⟨V, answer, limit,
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mpr ⟨tV, hPB_tV, htV⟩,
    hlimO.computableInPolyTime hPB_lim hPB_lim, hlim, ⟨D, hans'⟩, hcomp, hsound⟩

/- Domain-general `DSPACE`/`BigO` helpers kept here to avoid hub rebuild churn; candidate for
future extraction to `Computability.Complexity.Classes.Space`. -/

/-- Witness `ComputableInSpaceWithOutput` for `A ∈ DSPACE enc s`. -/
theorem exists_computableInSpace_of_mem_DSPACE {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s) :
    ∃ dec : α → Bool,
      ComputableInSpaceWithOutput dec enc encBool (fun a => s (enc a).length) ∧
      ∀ a, a ∈ A ↔ dec a = true := by
  classical
  obtain ⟨c₁, c₂, t, hdec⟩ := hA
  refine ⟨MultiTapeTM.indicator A, ⟨fun a => t (enc a).length, max 1 (c₁ + c₂), ?_, ?_⟩, ?_⟩
  · exact hdec.mono (fun _ => le_rfl) fun a => by
      have hm : c₁ + c₂ ≤ max 1 (c₁ + c₂) := le_max_right _ _
      nlinarith
  · intro a
    simp only [encBool_apply, List.length_singleton]
    exact (le_max_left 1 (c₁ + c₂)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · intro a
    simp [MultiTapeTM.indicator]

/-- Compose a `((n + s n + 1) ^ d)` `ComputableInO` bound with input length `a ↦ (enc a).length`. -/
theorem computableInO_comp_length {α : Type} {enc : α ↪ List Bool}
    {s : ℕ → ℕ} {d : ℕ}
    (hs : ComputableInO s encUnary encUnary (fun n => (n + s n + 1) ^ d)
      (fun n => (n + s n + 1) ^ d)) :
    ∃ D, ComputableInO (fun a => s (enc a).length) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1) ^ D)
      (fun a => ((enc a).length + s (enc a).length + 1) ^ D) := by
  have hsO := computableInO_unary_of_bigO (B := fun n => n + s n) hs (fun n => Nat.le_add_left _ _)
  have hlen_pt : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (f := enc) (encIn := enc) (encOut := encBits) fun _ => rfl)
  obtain ⟨d1, hlenO⟩ := hlen_pt.exists_computableInO_pow
  set D := max d 1 + d1
  have hstep (a : α) :
      ((enc a).length + 1) ^ d1 + ((enc a).length + s (enc a).length + 1) ^ max d 1 ≤
        2 * (((enc a).length + s (enc a).length + 1) ^ D + 1) := by
    have hA : ((enc a).length + 1) ^ d1 ≤ ((enc a).length + s (enc a).length + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) d1).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))
    have hB : ((enc a).length + s (enc a).length + 1) ^ max d 1 ≤
        ((enc a).length + s (enc a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
    omega
  exact ⟨D, ((hsO.comp hlenO).mono 2 hstep hstep).computableInO⟩

/-- **`poly(|enc a|, s)`-verifier-time `DSPACE(s)` interactive proof step (after GKR §4.1–§4.2)**:
an intermediate step rather than full GKR Theorem 4.4 (see module docstring for resource scope).
Every decision problem `A ∈ DSPACE enc s` whose space bound `s : ℕ → ℕ` is unary-computable in
`poly(n, s n)` time has a perfectly complete interactive proof with:
* verifier time `poly(|enc a|, s |enc a|)` (`ComputesOracleInTimeOn`),
* deterministic stateless honest prover with per-message runtime
  `C * 2 ^ (D * s |enc a|) * (|encProd enc encBits (a, msg)| + 1) ^ D` (`ComputableInOWithOutput`)
  and total prover work across all `≤ tV a` queries bounded by
  `C_tot * 2 ^ (D_tot * (s |enc a| + log₂(|enc a| + 2)))`,
* exact completeness `1` on `a ∈ A`, and
* soundness error at most `1 / 3` on `a ∉ A` against every unbounded stateful `Prover Unit`. -/
theorem exists_doublyEfficient_of_mem_DSPACE {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ∃ d, ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ (V : α → FunctionOracleComp Unit Bool)
        (answer : α → List Bool → List Bool)
        (limit : α → ℕ)
        (tV : α → ℕ) (CV DV DL C D C_tot D_tot : ℕ),
      ComputesOracleInTimeOn enc encBool tV V ∧
      (∀ a, tV a ≤ CV * ((enc a).length + s (enc a).length + 1) ^ DV) ∧
      ComputableInOWithOutput limit enc encUnary
        (fun a => ((enc a).length + s (enc a).length + 1) ^ DL)
        (fun a => ((enc a).length + s (enc a).length + 1) ^ DL) ∧
      (∀ a msg, (answer a msg).length ≤ limit a) ∧
      ComputableInOWithOutput (fun p : α × List Bool => answer p.1 p.2)
        (encProd enc encBits) encBits
        (fun p => C * 2 ^ (D * s (enc p.1).length) * ((encProd enc encBits p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * s (enc p.1).length) * ((encProd enc encBits p).length + 1) ^ D) ∧
      (∀ a msg, msg.length ≤ tV a →
        tV a * (C * 2 ^ (D * s (enc a).length) * ((encProd enc encBits (a, msg)).length + 1) ^ D) ≤
          C_tot * 2 ^ (D_tot * (s (enc a).length + Nat.log2 ((enc a).length + 2)))) ∧
      (∀ a ∈ A, acceptProb (V a) (Complexity.Prover.stateless fun q => answer a q.2) = 1) ∧
      (∀ a ∉ A, ∀ P : Complexity.Prover Unit, acceptProb (V a) P ≤ 1 / 3) := by
  obtain ⟨d0, hs0⟩ := hs
  have hr : ∃ d, ComputableInO (fun _ : α => (1 : ℕ)) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1 + 1) ^ d)
      (fun a => ((enc a).length + s (enc a).length + 1 + 1) ^ d) :=
    computableInO_of_polyTime_bound (ComputableInPolyTime.const 1)
      (B := fun a => (enc a).length + s (enc a).length + 1) (fun a => by omega)
  obtain ⟨V, answer, limit, tV, CV, DV, DL, C, D, C_tot, D_tot,
      htV, htV_le, hlimO, hlim, hans, htot, hcomp, hsound⟩ :=
    exists_stateless_doublyEfficient_of_computableInSpace
      (exists_computableInSpace_of_mem_DSPACE hA) (computableInO_comp_length hs0) hr
  refine ⟨V, answer, limit, tV, CV * 2 ^ DV, DV, DL, C, D, C_tot * 2 ^ D_tot, D_tot,
    htV, fun a => (htV_le a).trans (mul_pow_comp_le (by omega) (by decide) le_rfl),
    hlimO, hlim, hans, fun a msg hmsg => (htot a msg hmsg).trans_eq (by ring),
    hcomp, fun a ha P => by simpa using hsound a ha P⟩

/-- **`IsOraclePPTOn` and amplified `DSPACE(s)` step (after GKR §4.1–§4.2)**:
when `s` and the repetition count `r` are unary polynomial-time, the verifier is strict oracle
polynomial time (`IsOraclePPTOn`), the honest prover is stateless with per-message runtime
`2 ^ O(s |enc a|) * poly(|enc a|, |msg|)`, completeness is `1`, and soundness is at most
`(1 / 3) ^ r a` (not full GKR Theorem 4.4; see module docstring for resource scope). -/
theorem exists_doublyEfficient_of_mem_DSPACE_polyTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} {r : α → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ∃ (V : α → FunctionOracleComp Unit Bool)
        (answer : α → List Bool → List Bool)
        (limit : α → ℕ),
      IsOraclePPTOn enc encBool V ∧
      ComputableInPolyTime limit enc encUnary ∧
      (∀ a msg, (answer a msg).length ≤ limit a) ∧
      (∃ D : ℕ, ComputableInOWithOutput (fun p : α × List Bool => answer p.1 p.2)
        (encProd enc encBits) encBits
        (fun p => 2 ^ (D * s (enc p.1).length) * ((encProd enc encBits p).length + 1) ^ D)
        (fun p => 2 ^ (D * s (enc p.1).length) * ((encProd enc encBits p).length + 1) ^ D)) ∧
      (∀ a ∈ A, acceptProb (V a) (Complexity.Prover.stateless fun q => answer a q.2) = 1) ∧
      (∀ a ∉ A, ∀ P : Complexity.Prover Unit, acceptProb (V a) P ≤ (1 / 3 : ℝ≥0∞) ^ r a) :=
  exists_stateless_doublyEfficient_of_computableInSpace_polyTime
    (exists_computableInSpace_of_mem_DSPACE hA)
    (hs.comp (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (f := enc) (encIn := enc) (encOut := encBits) fun _ => rfl)))
    hr

end Cslib.Interactive.GKR
