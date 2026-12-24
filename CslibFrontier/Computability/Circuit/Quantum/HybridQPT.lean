/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.IID

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Uniform hybrid quantum-classical polynomial time

This module defines a library-level complexity predicate `Cslib.Quantum.IsHybridQPTOn` (original
formalization infrastructure; no single cited definition) for `PMF`-valued computations performed
by a uniform strict probabilistic polynomial-time classical multi-tape Turing machine interleaved
with fresh-register quantum circuit executions over the canonical `{H, NOT, CNOT, Toffoli}` gate set
(`Cslib.Quantum.GateCode`).

Rather than introducing a second machine model, `IsHybridQPTOn` specializes the existing
single-channel strict oracle-PPT predicate `Cslib.Probability.IsOraclePPTOn` to a stateless
circuit-sampling oracle `Cslib.Quantum.circuitSampleOracle`. Each request
(`Cslib.Quantum.CircuitSampleRequest`) specifies a unary register width `width`, a list of
`GateCode`s, and a classical input word `input`; when well formed (`input.length ≤ width` and every
gate satisfies `GateCode.WellFormed width`), the oracle prepares `inputState width input`, runs
`Circuit.ofCodes width gates`, and returns the full computational-basis measurement outcome as a
`List Bool` of length `width` via `Cslib.Quantum.measureOut`. Non-canonical words and ill-formed
requests return `[]`, and `IsHybridQPTOn` additionally requires every external query on every
execution path to be a canonically encoded, well-formed request.

## Model scope

* **No persistent quantum memory across calls:** every oracle call prepares a fresh
  computational-basis register and measures every qubit at the end. This keeps the model over
  `GateCode` pure states with no density matrices, and directly distinguishes it from stateful
  device-controller models that retain entangled registers across rounds (such as the UC quantum
  output-law predicate in the cryptography subtree).
* **Genuine polynomial resource bounds:** because `width` is encoded in unary and `gates` as a
  framed list of `encGateCode` words, the single uniform polynomial clock `T = c * (|x| + 1) ^ d` of
  the witnessing `Turing.MultiTapePTM` simultaneously bounds classical runtime (including circuit
  generation, reply reading, and loop control), the number of circuit calls (`≤ T`), each call's
  `width + gates.length + input.length` (`≤ T`), total qubit width (`≤ T * T`), and total gate count
  (`≤ T * T`) in `IsHybridQPTOn.exists_resource_bounds`, while `IsHybridQPTOn.length_le` gives a
  polynomial bound on every supported encoded output length.
* **Support-only loop invariants:** `IsHybridQPTOn.iterateWith_spec` and
  `IsHybridQPTOn.finFoldlM_spec` require the state-size invariant only on outcomes supported under
  the actual `PMF` transition law (and allow a randomized initial-state distribution), not under
  arbitrary adversarial oracle replies. Internally, the compiled oracle-PPT loop clamps any
  out-of-budget state to the previous state using a polynomial-time unary majorant; on every
  supported run against `circuitSampleOracle`, the clamp is inactive.
* **Universe:** `α` and `β` live in `Type`, matching `Cslib.Probability.IsOraclePPTOn` composition,
  `Cslib.Probability.IsOraclePPTOn.query_bounds`, and `Cslib.ProbOracleComp.QueriesSatisfy`.

## Main definitions

* `Cslib.Quantum.CircuitSampleRequest`, `Cslib.Quantum.CircuitSampleRequest.enc`,
  `Cslib.Quantum.CircuitSampleRequest.dec`: structured request and total polynomial-time decoder
  for a single `GateCode` circuit execution and full measurement.
* `Cslib.Quantum.CircuitSampleRequest.WellFormed`, `Cslib.Quantum.CircuitSampleRequest.codec`,
  `Cslib.Quantum.CircuitSampleRequest.IsValidWord`, `Cslib.Quantum.CircuitSampleRequest.widthCost`,
  `Cslib.Quantum.CircuitSampleRequest.gateCost`, `Cslib.Quantum.CircuitSampleRequest.sample`:
  well-formedness, computable single-channel `OracleCodec`, per-request cost functions, and exact
  measurement semantics.
* `Cslib.Quantum.circuitSampleOracle`, `Cslib.Quantum.evalCircuitOracle`: stateless word-level
  circuit-sampling oracle and `PMF` semantics of `FunctionOracleComp Unit` programs.
* `Cslib.Quantum.IsHybridQPTOn`: uniform strict hybrid quantum-classical polynomial time on
  explicitly encoded input and output types.

## Main results

* `Cslib.Quantum.CircuitSampleRequest.width_add_gates_length_le_enc`: unary width, gate count, and
  input length are bounded by the encoded request length.
* `Cslib.Quantum.IsHybridQPTOn.length_le`, `Cslib.Quantum.IsHybridQPTOn.finite_support`,
  `Cslib.Quantum.IsHybridQPTOn.exists_resource_bounds`: polynomial output-length bound, finite
  support, and simultaneous halting-machine, call-count, per-call, total-width, and total-gate
  polynomial bounds.
* `Turing.MultiTapeTM.ComputableInPolyTime.isHybridQPTOn`,
  `Cslib.Probability.IsPPTOn.isHybridQPTOn`: embeddings of deterministic polynomial-time functions
  and closed strict-PPT programs.
* `Cslib.Quantum.IsHybridQPTOn.measureCircuit`, `Cslib.Quantum.IsHybridQPTOn.measureCircuitOut`,
  `Cslib.Quantum.UniformCircuitFamily.isHybridQPTOn`: single polytime-generated `GateCode` circuit
  measurement steps (raw and with polytime classical decoding) and uniform circuit families.
* `Cslib.Quantum.IsHybridQPTOn.congr`, `Cslib.Quantum.IsHybridQPTOn.bind`,
  `Cslib.Quantum.IsHybridQPTOn.bind_with`,
  `Cslib.Quantum.IsHybridQPTOn.preprocess`, `Cslib.Quantum.IsHybridQPTOn.map`,
  `Cslib.Quantum.IsHybridQPTOn.map_with`, `Cslib.Quantum.IsHybridQPTOn.cond`,
  `Cslib.Quantum.IsHybridQPTOn.ite`: sequential composition and conditional closure.
* `Cslib.Quantum.IsHybridQPTOn.mapMWith`, `Cslib.Quantum.IsHybridQPTOn.piFin_ofFn`,
  `Cslib.Quantum.IsHybridQPTOn.iid_ofFn`: polynomial-length list traversal, independent indexed
  sampling, and i.i.d. pool sampling.
* `Cslib.Quantum.IsHybridQPTOn.iterateWith_spec`, `Cslib.Quantum.IsHybridQPTOn.finFoldlM_spec`:
  polynomial-length homogeneous and round-indexed adaptive loops from randomized initial states
  with polynomially bounded supported-state encoding length.
-/

namespace Cslib.Quantum

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Circuit-sampling requests and stateless oracle -/

public section

/-- A single stateless quantum circuit-sampling request: prepare `inputState width input` on a fresh
`width`-qubit register, apply `gates` in order, and measure every qubit in the computational
basis. -/
@[ext]
structure CircuitSampleRequest where
  /-- Number of qubits in the fresh register (encoded in unary). -/
  width : ℕ
  /-- Elementary `{H, NOT, CNOT, Toffoli}` gate codes, applied first to last. -/
  gates : List GateCode
  /-- Classical basis word loaded into the leading qubits (padded with `false` to `width`). -/
  input : List Bool
  deriving @[expose] DecidableEq, Inhabited

namespace CircuitSampleRequest

/-- Length-framed encoding of `CircuitSampleRequest`: unary `width`, framed list of `encGateCode`
gates, and raw bit-string `input`. -/
dec_structure enc dec : CircuitSampleRequest where
  width : Decoder.unary,
  gates : decGateCode.list,
  input : Decoder.bits

/-- A request is well formed when its classical input fits in the register and every gate code is
well formed on `width` qubits. -/
@[expose] def WellFormed (q : CircuitSampleRequest) : Prop :=
  q.input.length ≤ q.width ∧ ∀ g ∈ q.gates, g.WellFormed q.width

instance : DecidablePred WellFormed := fun q =>
  inferInstanceAs (Decidable (q.input.length ≤ q.width ∧ ∀ g ∈ q.gates, g.WellFormed q.width))

/-- Register width, gate count, and classical input length together never exceed the length of the
canonically encoded request word. -/
theorem width_add_gates_length_le_enc (q : CircuitSampleRequest) :
    q.width + q.gates.length + q.input.length ≤ (enc q).length := by
  have hg : q.gates.length ≤ (encList encGateCode q.gates).length :=
    length_le_length_encList encGateCode q.gates
  enc_len [enc_apply, encFields]

/-- Computable single-channel `OracleCodec` accepting exactly canonical `CircuitSampleRequest.enc`
words and returning raw `List Bool` measurement replies. -/
@[expose] def codec : OracleCodec Unit CircuitSampleRequest (fun _ => List Bool) where
  encodeQuery q := ((), enc q)
  decodeQuery req :=
    let q := dec.decode req.2
    if enc q = req.2 then some q else none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ q
    dsimp only
    split_ifs with h
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨fun hq => hq ▸ h, fun hq => by rw [← hq, dec.decode_enc]⟩
    · simp only [false_iff, Prod.mk.injEq, true_and]
      intro hq
      exact h (by rw [← hq, dec.decode_enc])
  encodeReply _ := Function.Embedding.refl _

/-- A word request on channel `Unit` is valid when it is the canonical encoding of a well-formed
`CircuitSampleRequest`. -/
@[expose] def IsValidWord (request : Unit × List Bool) : Prop :=
  ∃ q : CircuitSampleRequest, q.WellFormed ∧ enc q = request.2

/-- Qubit-width cost of a word request: `q.width` on a canonically encoded request `q`, and `0` on
non-canonical words. -/
@[expose] def widthCost (request : Unit × List Bool) : ℕ :=
  (codec.decodeQuery request).elim 0 CircuitSampleRequest.width

/-- Gate-count cost of a word request: `q.gates.length` on a canonically encoded request `q`, and
`0` on non-canonical words. -/
@[expose] def gateCost (request : Unit × List Bool) : ℕ :=
  (codec.decodeQuery request).elim 0 fun q => q.gates.length

/-- Exact computational-basis measurement distribution of a `CircuitSampleRequest`. Well-formed
requests run `Circuit.ofCodes q.width q.gates` on `inputState q.width q.input` and return the
measured `q.width`-bit list via `measureOut`; ill-formed requests are rejected with `[]`. -/
@[expose] noncomputable def sample (q : CircuitSampleRequest) : PMF (List Bool) :=
  if q.WellFormed then
    measureOut (Circuit.run (Circuit.ofCodes q.width q.gates) (inputState q.width q.input))
      (Circuit.norm_run _ _) List.ofFn
  else
    PMF.pure []

end CircuitSampleRequest

/-- Stateless word-level quantum circuit-sampling oracle over `GateCode`. Non-canonical words and
ill-formed requests both return `[]`. -/
@[expose] noncomputable def circuitSampleOracle : Unit × List Bool → PMF (List Bool) :=
  CircuitSampleRequest.codec.functionOracle CircuitSampleRequest.sample

/-- Output distribution of a single-channel `FunctionOracleComp Unit` program interpreted against
fresh uniform private coins and the stateless `circuitSampleOracle`. -/
@[expose] noncomputable def evalCircuitOracle {β : Type*}
    (program : FunctionOracleComp Unit β) : PMF β :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle circuitSampleOracle) program

/-- Library construction (no cited definition): uniform strict **hybrid quantum-classical polynomial
time** on encoded types, over `GateCode` (`{H, NOT, CNOT, Toffoli}`) with fresh-register full
computational-basis measurements.

One uniform strict oracle-PPT multi-tape Turing machine (`IsOraclePPTOn`) realizes `law` against
`circuitSampleOracle`, and every external query on every execution path satisfies
`CircuitSampleRequest.IsValidWord`. -/
@[expose, fun_prop]
def IsHybridQPTOn {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (law : α → PMF β) : Prop :=
  ∃ program : α → FunctionOracleComp Unit β,
    IsOraclePPTOn input output program ∧
    (∀ a, (program a).QueriesSatisfy CircuitSampleRequest.IsValidWord) ∧
    ∀ a, evalCircuitOracle (program a) = law a

end

/-! ### 2. Internal oracle-semantics and cost helpers -/

private example (q : CircuitSampleRequest) :
    CircuitSampleRequest.enc q =
      encProd encUnary (encProd (encList encGateCode) encBits) (q.width, q.gates, q.input) :=
  rfl

private theorem widthCost_add_gateCost_le (request : Unit × List Bool) :
    CircuitSampleRequest.widthCost request + CircuitSampleRequest.gateCost request ≤
      request.2.length := by
  unfold CircuitSampleRequest.widthCost CircuitSampleRequest.gateCost
  cases hd : CircuitSampleRequest.codec.decodeQuery request with
  | none => simp
  | some q =>
    have hreq := (CircuitSampleRequest.codec.decodeQuery_eq_some_iff request q).mp hd
    have hw : CircuitSampleRequest.enc q = request.2 := congrArg Prod.snd hreq
    have hle := q.width_add_gates_length_le_enc
    simp only [Option.elim_some, ← hw]
    omega

private theorem evalCircuitOracle_bind {α β : Type} (p : FunctionOracleComp Unit α)
    (f : α → FunctionOracleComp Unit β) :
    evalCircuitOracle (p >>= f) = (evalCircuitOracle p).bind (fun a => evalCircuitOracle (f a)) :=
  OracleComp.evalWith_bind _ p f

private theorem evalCircuitOracle_map {α β : Type} (f : α → β) (p : FunctionOracleComp Unit α) :
    evalCircuitOracle (f <$> p) = (evalCircuitOracle p).map f :=
  OracleComp.evalWith_map _ f p

private theorem evalCircuitOracle_query_enc (q : CircuitSampleRequest) :
    evalCircuitOracle (ProbOracleComp.query
      (spec := fun _ : Unit × List Bool => List Bool)
      ((), CircuitSampleRequest.enc q)) = q.sample := by
  change OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle circuitSampleOracle)
    (OracleComp.query (Sum.inr (CircuitSampleRequest.codec.encodeQuery q))) = q.sample
  rw [OracleComp.evalWith_query]
  change CircuitSampleRequest.codec.functionOracle CircuitSampleRequest.sample
    (CircuitSampleRequest.codec.encodeQuery q) = q.sample
  rw [OracleCodec.functionOracle_encodeQuery, PMF.monad_map_eq_map]
  exact PMF.map_id q.sample

private theorem evalCircuitOracle_mapM {Item Result : Type} (xs : List Item)
    (f : Item → FunctionOracleComp Unit Result) :
    evalCircuitOracle (xs.mapM f) = xs.mapM (fun x => evalCircuitOracle (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, evalCircuitOracle, OracleComp.evalWith_bind,
      OracleComp.evalWith_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at ih ⊢
    simp only [ih]

private theorem pmf_mapM_range_eq_piFin {β : Type} :
    ∀ (k : ℕ) (f : ℕ → PMF β),
      (List.range k).mapM f =
        (Cslib.Probability.PMF.piFin fun i : Fin k => f i.val).map List.ofFn
  | 0, f => by
    rw [show Cslib.Probability.PMF.piFin (fun i : Fin 0 => f i.val) =
      PMF.pure (fun i => i.elim0) from rfl]
    simp [PMF.monad_pure_eq_pure]
  | k + 1, f => by
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    simp only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [pmf_mapM_range_eq_piFin k (fun j => f (j + 1)),
      show Cslib.Probability.PMF.piFin (fun i : Fin (k + 1) => f i.val) =
        (f 0).bind fun a => (Cslib.Probability.PMF.piFin fun j : Fin k => f (j.val + 1)).map
          (Fin.cons a) from rfl]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]
    rfl

private theorem queriesSatisfy_and {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p q : ι → Prop} {program : OracleComp spec α}
    (hp : OracleComp.QueriesSatisfy p program)
    (hq : OracleComp.QueriesSatisfy q program) :
    OracleComp.QueriesSatisfy (fun x => p x ∧ q x) program := by
  induction program with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | liftBind x cont ih =>
    obtain ⟨hpx, hpcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    obtain ⟨hqx, hqcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨⟨hpx, hqx⟩, fun r => ih r (hpcont r) (hqcont r)⟩

private theorem queriesSatisfy_iterate {ι : Type} {spec : OracleSpec ι} {σ : Type}
    {p : ι → Prop} {step : σ → OracleComp spec σ}
    (hstep : ∀ s, OracleComp.QueriesSatisfy p (step s)) (count : ℕ) (initial : σ) :
    OracleComp.QueriesSatisfy p (OracleComp.iterate count step initial) := by
  simpa only [OracleComp.QueriesSatisfy, Nat.mul_zero] using
    OracleComp.IsCostBounded.iterate hstep count initial

/-! ### 3. Resource bounds, embeddings, and closure properties -/

public section

namespace IsHybridQPTOn

variable {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool}

/-- Distributional equality preserves `IsHybridQPTOn` with the same witnessing program. -/
theorem congr {law law' : α → PMF γ} (h : IsHybridQPTOn input output law)
    (heq : ∀ a, law a = law' a) : IsHybridQPTOn input output law' := by
  obtain ⟨program, hprog, hvalid, hlaw⟩ := h
  exact ⟨program, hprog, hvalid, fun a => (hlaw a).trans (heq a)⟩

/-- Every supported encoded output of an `IsHybridQPTOn` computation has polynomially bounded
length. -/
theorem length_le {law : α → PMF γ} (h : IsHybridQPTOn input output law) :
    ∃ c d : ℕ, ∀ a b, b ∈ (law a).support →
      (output b).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨program, hprog, _, hlaw⟩ := h
  obtain ⟨c, d, hlen⟩ := hprog.length_le
  refine ⟨c, d, fun a b hb => ?_⟩
  refine hlen a Unit (fun q s => (circuitSampleOracle q).map (·, s)) () () b ?_
  rw [ProbOracleComp.runWith_memoryless]
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨b, show b ∈ (evalCircuitOracle (program a)).support from (hlaw a).symm ▸ hb, rfl⟩

/-- Every `IsHybridQPTOn` output distribution has finite support. -/
theorem finite_support {law : α → PMF γ} (h : IsHybridQPTOn input output law) (a : α) :
    (law a).support.Finite := by
  obtain ⟨c, d, hlen⟩ := h.length_le
  exact ((List.finite_length_le Bool (c * ((input a).length + 1) ^ d)).preimage
    output.injective.injOn).subset fun b hb => hlen a b hb

/-- Extract a single witnessing program, a halting finite-control oracle Turing machine, and one
polynomial clock `T = c * ((input a).length + 1) ^ d` simultaneously bounding classical runtime,
the number of quantum circuit calls (`≤ T`), every queried circuit's `width + gates.length +
input.length` (`≤ T`, with every query canonically encoded and well formed), total qubit width
(`≤ T * T`), and total quantum gate count (`≤ T * T`) on every execution path. -/
theorem exists_resource_bounds {law : α → PMF γ} (h : IsHybridQPTOn input output law) :
    ∃ (program : α → FunctionOracleComp Unit γ)
      (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ),
      ∀ a,
        let T := c * ((input a).length + 1) ^ d
        evalCircuitOracle (program a) = law a ∧
        (∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
            ProbOracleComp.runWith oracle (machine.runOracle T (input a)) s ∧
          ∀ final ∈ (ProbOracleComp.runWith oracle
              (machine.runOracleConfigFrom T (machine.initialConfig (input a))) s).support,
            final.1.tapes.state = none) ∧
        (law a).map output = evalCircuitOracle (machine.runOracle T (input a)) ∧
        (program a).IsQueryBounded T ∧
        (program a).QueriesSatisfy (fun req =>
          ∃ q : CircuitSampleRequest, q.WellFormed ∧
            CircuitSampleRequest.enc q = req.2 ∧
            q.width + q.gates.length + q.input.length ≤ T) ∧
        OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) CircuitSampleRequest.widthCost) (program a) (T * T) ∧
        OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) CircuitSampleRequest.gateCost) (program a) (T * T) := by
  obtain ⟨program, hprog, hvalid, hlaw⟩ := h
  obtain ⟨k, Control, hfin, machine, c₁, d₁, hmach⟩ := hprog.exists_halting_polyClock
  obtain ⟨c₂, d₂, hqb⟩ := hprog.query_bounds
  refine ⟨program, k, Control, hfin, machine, max c₁ c₂, max d₁ d₂, fun a => ?_⟩
  intro T
  have hT₁ : c₁ * ((input a).length + 1) ^ d₁ ≤ T :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hT₂ : c₂ * ((input a).length + 1) ^ d₂ ≤ T :=
    Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have hrun : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
        ProbOracleComp.runWith oracle (machine.runOracle T (input a)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom T (machine.initialConfig (input a))) s).support,
        final.1.tapes.state = none := fun State oracle s => by
    obtain ⟨hout, hhalt⟩ := hmach a State oracle s
    refine ⟨hout.trans (machine.run_interpret_runOracle_eq_of_halted oracle (input a) hT₁ s
      hhalt).symm, fun final hfinal => hhalt final ?_⟩
    rwa [machine.run_interpret_runOracleConfigFrom_eq_of_halted oracle _ hT₁ s hhalt] at hfinal
  have hmlaw : (law a).map output = evalCircuitOracle (machine.runOracle T (input a)) := by
    have h1 := congrArg (PMF.map Prod.fst)
      (hrun Unit (fun q s => (circuitSampleOracle q).map (·, s)) ()).1
    rw [ProbOracleComp.runWith_memoryless, ProbOracleComp.runWith_memoryless,
      PMF.map_comp, PMF.map_comp, PMF.map_comp] at h1
    change PMF.map output (evalCircuitOracle (program a)) =
      PMF.map id (evalCircuitOracle (machine.runOracle T (input a))) at h1
    simpa only [hlaw a, PMF.map_id] using h1
  have hcalls : (program a).IsQueryBounded T := (hqb a).1.mono hT₂
  have hsize : (program a).QueriesSatisfy fun req => req.2.length ≤ T :=
    (hqb a).2.mono fun _ hr => hr.trans hT₂
  have hboth : (program a).QueriesSatisfy fun req =>
      ∃ q : CircuitSampleRequest, q.WellFormed ∧
        CircuitSampleRequest.enc q = req.2 ∧
        q.width + q.gates.length + q.input.length ≤ T :=
    (queriesSatisfy_and (hvalid a) hsize).mono fun
      | .inl _, _ => trivial
      | .inr req, ⟨⟨q, hwf, henc⟩, hlen⟩ =>
        ⟨q, hwf, henc, q.width_add_gates_length_le_enc.trans (henc ▸ hlen)⟩
  have hcost (cost : Unit × List Bool → ℕ) (hc : ∀ r, cost r ≤ r.2.length) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (program a) (T * T) :=
    hcalls.mul_of_le_of_queriesSatisfy hsize fun
      | .inl _, _ => by simp
      | .inr req, hlen => by
        simpa only [Sum.elim_inr, one_mul] using (hc req).trans hlen
  exact ⟨hlaw a, hrun, hmlaw, hcalls, hboth,
    hcost _ fun r => (Nat.le_add_right _ _).trans (widthCost_add_gateCost_le r),
    hcost _ fun r => (Nat.le_add_left _ _).trans (widthCost_add_gateCost_le r)⟩

/-- Sequence two `IsHybridQPTOn` computations via `PMF.bind`. -/
@[fun_prop]
theorem bind {first : α → PMF β} {second : β → PMF γ}
    (hfirst : IsHybridQPTOn input middle first)
    (hsecond : IsHybridQPTOn middle output second) :
    IsHybridQPTOn input output (fun a => (first a).bind second) := by
  obtain ⟨p₁, hp₁, hv₁, hl₁⟩ := hfirst
  obtain ⟨p₂, hp₂, hv₂, hl₂⟩ := hsecond
  refine ⟨fun a => p₁ a >>= p₂, hp₁.bind hp₂,
    fun a => (hv₁ a).bind hv₂, fun a => ?_⟩
  rw [evalCircuitOracle_bind]
  simp only [hl₁, hl₂]

/-- Sequence two `IsHybridQPTOn` computations where the continuation also reads the original
input. -/
@[fun_prop]
theorem bind_with {first : α → PMF β} {second : α → β → PMF γ}
    (hfirst : IsHybridQPTOn input middle first)
    (hsecond : IsHybridQPTOn (encProd input middle) output (fun p => second p.1 p.2)) :
    IsHybridQPTOn input output (fun a => (first a).bind (second a)) := by
  obtain ⟨p₁, hp₁, hv₁, hl₁⟩ := hfirst
  obtain ⟨p₂, hp₂, hv₂, hl₂⟩ := hsecond
  refine ⟨fun a => p₁ a >>= fun b => p₂ (a, b),
    hp₁.bind_with (second := fun a b => p₂ (a, b)) hp₂,
    fun a => (hv₁ a).bind fun b => hv₂ (a, b), fun a => ?_⟩
  rw [evalCircuitOracle_bind]
  simp only [hl₁, hl₂]

/-- Deterministic polynomial-time preprocessing preserves `IsHybridQPTOn`. -/
@[fun_prop]
theorem preprocess {law : β → PMF γ} {prepare : α → β}
    (hlaw : IsHybridQPTOn middle output law)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsHybridQPTOn input output (fun a => law (prepare a)) := by
  obtain ⟨p, hp, hv, hl⟩ := hlaw
  exact ⟨fun a => p (prepare a), hp.preprocess hprepare, fun a => hv (prepare a),
    fun a => hl (prepare a)⟩

/-- Deterministic polynomial-time postprocessing preserves `IsHybridQPTOn`. -/
@[fun_prop]
theorem map {law : α → PMF β} {f : β → γ}
    (hlaw : IsHybridQPTOn input middle law)
    (hf : ComputableInPolyTime f middle output) :
    IsHybridQPTOn input output (fun a => (law a).map f) := by
  obtain ⟨p, hp, hv, hl⟩ := hlaw
  refine ⟨fun a => f <$> p a, hp.map hf,
    fun a => (OracleComp.queriesSatisfy_map_iff _ _).mpr (hv a), fun a => ?_⟩
  simp only [evalCircuitOracle, OracleComp.evalWith_map]
  exact congrArg (PMF.map f) (hl a)

/-- Deterministic polynomial-time postprocessing capturing the original input preserves
`IsHybridQPTOn`. -/
@[fun_prop]
theorem map_with {law : α → PMF β} {f : α → β → γ}
    (hlaw : IsHybridQPTOn input middle law)
    (hf : ComputableInPolyTime (fun p => f p.1 p.2) (encProd input middle) output) :
    IsHybridQPTOn input output (fun a => (law a).map (f a)) := by
  obtain ⟨p, hp, hv, hl⟩ := hlaw
  refine ⟨fun a => f a <$> p a, hp.map_with hf,
    fun a => (OracleComp.queriesSatisfy_map_iff _ _).mpr (hv a), fun a => ?_⟩
  simp only [evalCircuitOracle, OracleComp.evalWith_map]
  exact congrArg (PMF.map (f a)) (hl a)

/-- Branch on a polynomial-time Boolean condition, executing only the selected branch. -/
@[fun_prop]
theorem cond {condition : α → Bool} {yes no : α → PMF γ}
    (hcondition : ComputableInPolyTime condition input encBool)
    (hyes : IsHybridQPTOn input output yes)
    (hno : IsHybridQPTOn input output no) :
    IsHybridQPTOn input output (fun a => if condition a then yes a else no a) := by
  obtain ⟨py, hpy, hvy, hly⟩ := hyes
  obtain ⟨pn, hpn, hvn, hln⟩ := hno
  refine ⟨fun a => if condition a then py a else pn a,
    IsOraclePPTOn.cond hcondition hpy hpn,
    fun a => by
      dsimp only
      split_ifs
      · exact hvy a
      · exact hvn a,
    fun a => by
      dsimp only
      split_ifs
      · exact hly a
      · exact hln a⟩

/-- Branch on a polynomial-time decidable proposition, executing only the selected branch. -/
@[fun_prop]
theorem ite {condition : α → Prop} [∀ a, Decidable (condition a)] {yes no : α → PMF γ}
    (hcondition : ComputableInPolyTime (fun a => decide (condition a)) input encBool)
    (hyes : IsHybridQPTOn input output yes)
    (hno : IsHybridQPTOn input output no) :
    IsHybridQPTOn input output (fun a => if condition a then yes a else no a) :=
  (cond hcondition hyes hno).congr fun a => by simp only [decide_eq_true_eq]

/-- A single polynomial-time generated, well-formed `GateCode` circuit execution followed by full
computational-basis measurement returning the `width a`-bit outcome list is `IsHybridQPTOn`. -/
theorem measureCircuit {width : α → ℕ} {gates : α → List GateCode} {init : α → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGateCode))
    (hinit : ComputableInPolyTime init input encBits)
    (hinit_le : ∀ a, (init a).length ≤ width a)
    (hwf : ∀ a, ∀ g ∈ gates a, g.WellFormed (width a)) :
    IsHybridQPTOn input encBits fun a =>
      measureOut
        (Circuit.run (Circuit.ofCodes (width a) (gates a)) (inputState (width a) (init a)))
        (Circuit.norm_run _ _) List.ofFn := by
  let req (a : α) : CircuitSampleRequest := ⟨width a, gates a, init a⟩
  have hreq : ComputableInPolyTime (fun a => CircuitSampleRequest.enc (req a)) input encBits :=
    (CircuitSampleRequest.enc_mk_polyTime hwidth hgates hinit).encoding_comp
  refine ⟨fun a => List.take (width a) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), CircuitSampleRequest.enc (req a)),
    IsOraclePPTOn.query_take () hreq hwidth,
    fun a => (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.QueriesSatisfy.query ⟨req a, ⟨hinit_le a, hwf a⟩, rfl⟩),
    fun a => ?_⟩
  have hqwf : (req a).WellFormed := ⟨hinit_le a, hwf a⟩
  rw [evalCircuitOracle_map, evalCircuitOracle_query_enc]
  simp only [CircuitSampleRequest.sample, hqwf, ↓reduceIte, req, measureOut_map]
  congr 1
  funext y
  exact List.take_of_length_le (by simp)

/-- A single polynomial-time generated, well-formed `GateCode` circuit execution followed by full
computational-basis measurement and polynomial-time classical readout decoding (capturing the
input) is `IsHybridQPTOn`. -/
theorem measureCircuitOut {width : α → ℕ} {gates : α → List GateCode} {init : α → List Bool}
    {decode : α → List Bool → γ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGateCode))
    (hinit : ComputableInPolyTime init input encBits)
    (hinit_le : ∀ a, (init a).length ≤ width a)
    (hwf : ∀ a, ∀ g ∈ gates a, g.WellFormed (width a))
    (hdecode : ComputableInPolyTime (fun p : α × List Bool => decode p.1 p.2)
      (encProd input encBits) output) :
    IsHybridQPTOn input output fun a =>
      measureOut
        (Circuit.run (Circuit.ofCodes (width a) (gates a)) (inputState (width a) (init a)))
        (Circuit.norm_run _ _) (fun y => decode a (List.ofFn y)) :=
  ((measureCircuit hwidth hgates hinit hinit_le hwf).map_with hdecode).congr fun _ =>
    measureOut_map _ _ _ _

/-- Traverse a polynomial-time computed list with an `IsHybridQPTOn` kernel capturing the original
input. -/
theorem mapMWith {Item Result : Type} {item : Item ↪ List Bool} {res : Result ↪ List Bool}
    {list : α → List Item} {law : α → Item → PMF Result}
    (hlist : ComputableInPolyTime list input (encList item))
    (hlaw : IsHybridQPTOn (encProd input item) res (fun p => law p.1 p.2)) :
    IsHybridQPTOn input (encList res) (fun a => (list a).mapM (law a)) := by
  obtain ⟨p, hp, hv, hl⟩ := hlaw
  refine ⟨fun a => (list a).mapM (fun x => p (a, x)),
    IsOraclePPTOn.mapMWith hlist hp,
    fun a => OracleComp.QueriesSatisfy.mapM fun x _ => hv (a, x),
    fun a => ?_⟩
  rw [evalCircuitOracle_mapM]
  simp only [hl]

/-- Draw `count a` independent samples from an indexed `IsHybridQPTOn` family (for a unary
polynomial-time `count`) and collect them as a list via `List.ofFn`. -/
theorem piFin_ofFn {count : α → ℕ} {law : α → ℕ → PMF γ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hlaw : IsHybridQPTOn (encProd input encUnary) output (fun p => law p.1 p.2)) :
    IsHybridQPTOn input (encList output) fun a =>
      (Cslib.Probability.PMF.piFin fun i : Fin (count a) => law a i.val).map List.ofFn :=
  (mapMWith (ComputableInPolyTime.unary_range' hcount) hlaw).congr fun a =>
    pmf_mapM_range_eq_piFin (count a) (law a)

/-- Draw `count a` independent, identically distributed samples from an `IsHybridQPTOn` law (for a
unary polynomial-time `count`) and collect them as a list via `List.ofFn`. -/
theorem iid_ofFn {count : α → ℕ} {law : α → PMF γ}
    (hlaw : IsHybridQPTOn input output law)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsHybridQPTOn input (encList output) fun a =>
      (Cslib.Probability.PMF.iid (law a) (count a)).map List.ofFn :=
  (piFin_ofFn (law := fun a _ => law a) hcount
    (hlaw.preprocess (ComputableInPolyTime.fst input encUnary))).congr fun a => by
      rw [Cslib.Probability.PMF.piFin_const]

end IsHybridQPTOn

/-- Every `UniformCircuitFamily` yields an `IsHybridQPTOn` full-register measurement law on raw
input words. -/
theorem UniformCircuitFamily.isHybridQPTOn (F : UniformCircuitFamily) :
    IsHybridQPTOn encBits encBits fun x =>
      measureOut
        (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (Circuit.norm_run _ _) List.ofFn := by
  have hlen : ComputableInPolyTime List.length encBits encUnary := by polytime
  exact IsHybridQPTOn.measureCircuit (F.computableInPolyTime_width.comp hlen)
    (F.computableInPolyTime_gates.comp hlen) ComputableInPolyTime.id'
    (fun x => F.le_width x.length) (fun x => F.wellFormed x.length)

end

/-! ### 4. Polynomial-length adaptive loops -/

private theorem pmf_bind_iterate_pure {σ : Type} (step : σ → PMF σ) (μ : PMF σ) :
    ∀ k : ℕ, (μ.bind fun s₀ => (fun ν => ν.bind step)^[k] (PMF.pure s₀)) =
      (fun ν => ν.bind step)^[k] μ
  | 0 => PMF.bind_pure μ
  | k + 1 => by
    simp only [Function.iterate_succ_apply', ← PMF.bind_bind, pmf_bind_iterate_pure step μ k]

private theorem evalCircuitOracle_iterate_clamp {σ : Type} {stateEncoding : σ ↪ List Bool}
    {prog : σ → FunctionOracleComp Unit σ} {step : σ → PMF σ}
    (hlaw : ∀ s, evalCircuitOracle (prog s) = step s)
    {B count : ℕ} {inv : ℕ → σ → Prop} {s₀ : σ} (hbase : inv 0 s₀)
    (hpreserve : ∀ i s, i < count → inv i s → ∀ next ∈ (step s).support, inv (i + 1) next)
    (hbound : ∀ i s, i ≤ count → inv i s → (stateEncoding s).length ≤ B) :
    ∀ i ≤ count,
      let cstep := fun s =>
        (fun next => if (stateEncoding next).length ≤ B then next else s) <$> prog s
      evalCircuitOracle (OracleComp.iterate i cstep s₀) =
          (fun ν => ν.bind step)^[i] (PMF.pure s₀) ∧
        ∀ s ∈ ((fun ν => ν.bind step)^[i] (PMF.pure s₀)).support, inv i s := by
  intro i hi cstep
  induction i with
  | zero =>
    exact ⟨rfl, fun s hs => (PMF.mem_support_pure_iff _ _).mp hs ▸ hbase⟩
  | succ i ih =>
    obtain ⟨heq, hinv⟩ := ih (Nat.le_of_succ_le hi)
    have hlt : i < count := hi
    refine ⟨?_, fun s hs => ?_⟩
    · rw [OracleComp.iterate_succ, Function.iterate_succ_apply', evalCircuitOracle_bind, heq]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
      dsimp only [cstep]
      rw [evalCircuitOracle_map, hlaw s]
      refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun next hnext => ?_).trans
        (PMF.map_id _)
      exact ite_eq_left (hbound (i + 1) next hi (hpreserve i s hlt (hinv s hs) next hnext))
    · rw [Function.iterate_succ_apply', PMF.mem_support_bind_iff] at hs
      obtain ⟨prev, hprev, hnext⟩ := hs
      exact hpreserve i prev hlt (hinv prev hprev) s hnext

private theorem iterate_indexed_eq_finFoldlM {σ : Type} (step : ℕ → σ → PMF σ) (s₀ : σ) :
    ∀ k : ℕ,
      (fun ν : PMF (ℕ × σ) => ν.bind fun p => (step p.1 p.2).map (p.1 + 1, ·))^[k]
          (PMF.pure (0, s₀)) =
        (Fin.foldlM k (fun s i => step i.val s) s₀).map (k, ·)
  | 0 => by
    simp [PMF.monad_pure_eq_pure]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_indexed_eq_finFoldlM step s₀ k,
      Fin.foldlM_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last, PMF.monad_bind_eq_bind, PMF.bind_map,
      PMF.map_bind, Function.comp_def]

public section

namespace IsHybridQPTOn

/-- Iterate an `IsHybridQPTOn` transition kernel (capturing the original input) for a unary
polynomial-time number of steps from a (possibly randomized) `IsHybridQPTOn` initial-state
distribution. The invariant and its polynomial encoded-length bound are required only on states
reachable in the `PMF` support of the actual transition law, and the final invariant is returned
alongside the certificate. -/
theorem iterateWith_spec {α σ : Type} {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
    {initial : α → PMF σ} {count : α → ℕ} {step : α → σ → PMF σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : IsHybridQPTOn input stateEncoding initial)
    (hstep : IsHybridQPTOn (encProd input stateEncoding) stateEncoding (fun p => step p.1 p.2))
    (invariant : α → ℕ → σ → Prop)
    (hbase : ∀ a, ∀ s ∈ (initial a).support, invariant a 0 s)
    (hpreserve : ∀ a i s, i < count a → invariant a i s →
      ∀ next ∈ (step a s).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i s, i ≤ count a → invariant a i s →
      (stateEncoding s).length ≤ size a) :
    IsHybridQPTOn input stateEncoding
        (fun a => (fun ν => ν.bind (step a))^[count a] (initial a)) ∧
      ∀ a s, s ∈ ((fun ν => ν.bind (step a))^[count a] (initial a)).support →
        invariant a (count a) s := by
  obtain ⟨initP, hinitP, hinitV, hinitL⟩ := hinitial
  obtain ⟨stepP, hstepP, hstepV, hstepL⟩ := hstep
  obtain ⟨c, d, hcd⟩ := hsize.exists_le
  let B (a : α) : ℕ := c * ((input a).length + 1) ^ d
  let cstep (a : α) (s : σ) : FunctionOracleComp Unit σ :=
    (fun next => if (stateEncoding next).length ≤ B a then next else s) <$> stepP (a, s)
  have hB : ComputableInPolyTime B input encUnary := by polytime [B]
  let encCtx := encProd input stateEncoding
  have hloopStep : IsOraclePPTOn (encProd encCtx stateEncoding) stateEncoding
      (fun q : (α × σ) × σ => cstep q.1.1 q.2) := by
    realize_ppt [cstep, encCtx]
  let cap (p : α × σ) : ℕ := max (stateEncoding p.2).length (B p.1)
  have hcap : PolyBounded (fun p : α × σ => (encCtx p).length) cap := by
    have h1 := (ComputableInPolyTime.fst input stateEncoding).polyBounded_length
    have h2 := (ComputableInPolyTime.snd input stateEncoding).polyBounded_length
    dsimp only [cap, B, encCtx] at h1 h2 ⊢
    growth_poly
  have hloop := (IsOraclePPTOn.iterateWith_spec
    (input := encCtx) (stateEncoding := stateEncoding)
    (count := fun p : α × σ => count p.1) (initial := Prod.snd)
    (step := fun (p : α × σ) s => cstep p.1 s)
    (hcount.comp (ComputableInPolyTime.fst input stateEncoding))
    (ComputableInPolyTime.snd input stateEncoding)
    hloopStep (fun p _ s => (stateEncoding s).length ≤ cap p)
    (fun _ => le_max_left _ _)
    (fun p _ s _ hs next hnext => by
      obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      split_ifs with hr
      · exact hr.trans (le_max_right _ _)
      · exact hs)
    hcap (fun _ _ _ _ hs => hs)).1
  have htrace (a : α) (s₀ : σ) (hs₀ : s₀ ∈ (initial a).support) :=
    evalCircuitOracle_iterate_clamp (stateEncoding := stateEncoding)
      (prog := fun s => stepP (a, s)) (step := step a) (fun s => hstepL (a, s))
      (B := B a) (count := count a) (inv := invariant a) (hbase a s₀ hs₀)
      (hpreserve a) (fun i s hi hinv => (hbound a i s hi hinv).trans (hcd a))
      (count a) le_rfl
  refine ⟨⟨fun a => initP a >>= fun s₀ => OracleComp.iterate (count a) (cstep a) s₀,
    hinitP.bind_with (second := fun a s₀ => OracleComp.iterate (count a) (cstep a) s₀) hloop,
    fun a => (hinitV a).bind fun s₀ => queriesSatisfy_iterate
      (fun s => (OracleComp.queriesSatisfy_map_iff _ _).mpr (hstepV (a, s))) (count a) s₀,
    fun a => ?_⟩, fun a s hs => ?_⟩
  · dsimp only
    rw [evalCircuitOracle_bind, hinitL a,
      ← pmf_bind_iterate_pure (step a) (initial a) (count a)]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => (htrace a s₀ hs₀).1
  · rw [← pmf_bind_iterate_pure (step a) (initial a) (count a), PMF.mem_support_bind_iff] at hs
    obtain ⟨s₀, hs₀, hs'⟩ := hs
    exact (htrace a s₀ hs₀).2 s hs'

/-- Round-indexed polynomial-length `for`-loop (`Fin.foldlM`) of an `IsHybridQPTOn` transition
kernel capturing both the original input and the unary round index `i < count a`, started from a
(possibly randomized) `IsHybridQPTOn` initial-state distribution. -/
theorem finFoldlM_spec {α σ : Type} {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
    {initial : α → PMF σ} {count : α → ℕ} {step : α → ℕ → σ → PMF σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : IsHybridQPTOn input stateEncoding initial)
    (hstep : IsHybridQPTOn (encProd input (encProd encUnary stateEncoding)) stateEncoding
      (fun ⟨a, i, s⟩ => step a i s))
    (invariant : α → ℕ → σ → Prop)
    (hbase : ∀ a, ∀ s ∈ (initial a).support, invariant a 0 s)
    (hpreserve : ∀ a i s, i < count a → invariant a i s →
      ∀ next ∈ (step a i s).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i s, i ≤ count a → invariant a i s →
      (stateEncoding s).length ≤ size a) :
    IsHybridQPTOn input stateEncoding
        (fun a => (initial a).bind fun s₀ =>
          Fin.foldlM (count a) (fun s i => step a i.val s) s₀) ∧
      ∀ a s, s ∈ ((initial a).bind fun s₀ =>
          Fin.foldlM (count a) (fun s i => step a i.val s) s₀).support →
        invariant a (count a) s := by
  let encIdx := encProd encUnary stateEncoding
  have hinit' : IsHybridQPTOn input encIdx (fun a => (initial a).map (0, ·)) :=
    hinitial.map ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id')
  have hstep' : IsHybridQPTOn (encProd input encIdx) encIdx
      (fun p : α × (ℕ × σ) => (step p.1 p.2.1 p.2.2).map (p.2.1 + 1, ·)) :=
    hstep.map_with (f := fun (p : α × (ℕ × σ)) next => (p.2.1 + 1, next)) (by polytime)
  have hsize' : PolyBounded (fun a => (input a).length)
      (fun a => 2 * count a + 1 + size a) := by
    have hc : PolyBounded (fun a => (input a).length) count :=
      hcount.polyBounded_length.mono fun a => by
        simp only [encUnary_apply, List.length_replicate, le_rfl]
    growth_poly
  obtain ⟨hiter, hinv⟩ := iterateWith_spec (stateEncoding := encIdx)
    (step := fun a (p : ℕ × σ) => (step a p.1 p.2).map (p.1 + 1, ·))
    hcount hinit' hstep' (fun a k p => p.1 = k ∧ invariant a k p.2)
    (fun a p hp => by
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact ⟨rfl, hbase a s hs⟩)
    (fun a k ⟨i, s⟩ hk ⟨hi, hs⟩ next hnext => by
      obtain ⟨s', hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      subst hi
      exact ⟨rfl, hpreserve a i s hk hs s' hs'⟩)
    hsize' (fun a k ⟨i, s⟩ hk ⟨hi, hs⟩ => by
      subst hi
      have hlen := hbound a i s hk hs
      dsimp only [encIdx]
      enc_len)
  have heq (a : α) :
      ((fun ν : PMF (ℕ × σ) => ν.bind fun p => (step a p.1 p.2).map (p.1 + 1, ·))^[count a]
          ((initial a).map (0, ·))).map Prod.snd =
        (initial a).bind fun s₀ => Fin.foldlM (count a) (fun s i => step a i.val s) s₀ := by
    rw [← pmf_bind_iterate_pure, PMF.bind_map, PMF.map_bind]
    refine congrArg (initial a).bind (funext fun s₀ => ?_)
    simp only [Function.comp_apply, iterate_indexed_eq_finFoldlM (step a) s₀ (count a),
      PMF.map_comp]
    exact PMF.map_id _
  refine ⟨(hiter.map (ComputableInPolyTime.snd encUnary stateEncoding)).congr heq,
    fun a s hs => ?_⟩
  rw [← heq a, PMF.mem_support_map_iff] at hs
  obtain ⟨⟨i, s'⟩, hp, rfl⟩ := hs
  exact (hinv a (i, s') hp).2

end IsHybridQPTOn

end

end Cslib.Quantum

public section

/-- A deterministic polynomial-time function gives a pure `IsHybridQPTOn` computation making no
quantum circuit queries. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.isHybridQPTOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f input output) :
    Cslib.Quantum.IsHybridQPTOn input output (fun a => PMF.pure (f a)) :=
  ⟨fun a => pure (f a), h.isOraclePPTOn (Operation := Unit),
    fun a => Cslib.OracleComp.QueriesSatisfy.pure (f a), fun _ => rfl⟩

/-- Every closed strict-PPT program embeds into `IsHybridQPTOn` via `ProbComp.eval`, making no
quantum circuit queries. -/
@[fun_prop]
theorem Cslib.Probability.IsPPTOn.isHybridQPTOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → Cslib.ProbComp β}
    (h : IsPPTOn input output program) :
    Cslib.Quantum.IsHybridQPTOn input output (fun a => Cslib.ProbComp.eval (program a)) :=
  ⟨fun a => Cslib.ProbOracleComp.sample (program a), h.isOraclePPTOn (Operation := Unit),
    fun a => Cslib.ProbOracleComp.QueriesSatisfy.sample (program a),
    fun a => Cslib.ProbOracleComp.evalWith_sumHandler_unifOracle_sample
      Cslib.Quantum.circuitSampleOracle (program a)⟩

end

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

section

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- Single-qubit Hadamard coin flip: certified `IsHybridQPTOn` with exact `1 / 2` outcome masses. -/
private example :
    let coin : Unit → PMF Bool := fun _ =>
      measureOut
        (Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) (inputState 1 []))
        (Circuit.norm_run _ _) (fun y => (List.ofFn y).headD false)
    IsHybridQPTOn encUnit encBool coin ∧ coin () true = 1 / 2 ∧ coin () false = 1 / 2 := by
  intro coin
  have hdec : ComputableInPolyTime (fun p : Unit × List Bool => p.2.headD false)
      (encProd encUnit encBits) encBool :=
    (ComputableInPolyTime.headD (encL := encBits) false).comp
      (ComputableInPolyTime.snd encUnit encBits)
  have hqpt : IsHybridQPTOn encUnit encBool coin :=
    IsHybridQPTOn.measureCircuitOut (width := fun _ => 1)
      (gates := fun _ => [⟨true, 0, []⟩]) (init := fun _ => [])
      (decode := fun _ bs => bs.headD false)
      (.const 1) (.const [GateCode.mk true 0 []]) (.const [])
      (fun _ => Nat.zero_le 1)
      (fun _ g hg => List.mem_singleton.mp hg ▸ ⟨Nat.zero_lt_one, rfl⟩)
      hdec
  have hmass (b : Bool) : coin () b = 1 / 2 := by
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? 1 ⟨true, 0, []⟩ = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨Nat.zero_lt_one, rfl⟩)
    have hrun : Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) (inputState 1 []) =
        ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (fun _ : Fin 1 => c) := by
      simp only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hg,
        Circuit.eval_cons, Circuit.eval_nil,
        GateCode.eval_toPlacedGate_hadamard_ket hg Nat.zero_lt_one]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hupd (f : Fin 1 → Bool) : Function.update f 0 c = fun _ => c :=
        funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
      simp [inputState, hupd]
    have hval : (Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) (inputState 1 [])).ofLp
        (fun _ => b) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [hrun, Fintype.sum_bool]
      cases b <;> simp [ket_apply, funext_iff]
    rw [show coin () b = measureOut _ _ (fun y : Fin 1 → Bool => (List.ofFn y).headD false) b
      from rfl, measureOut_apply, Finset.sum_eq_single (fun _ : Fin 1 => b)]
    · simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons, ↓reduceIte, measure_apply,
        hval, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, one_div]
    · intro y _ hy
      have hne : b ≠ y 0 := fun h => hy (funext fun i => by rw [Subsingleton.elim i 0, h])
      simp [List.ofFn_succ, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ⟨hqpt, hmass true, hmass false⟩

/-- Adaptive hybrid loop counting `n` sequential Hadamard coin flips, including the `n = 0`
boundary. -/
private example :
    let flip : PMF Bool :=
      measureOut (Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) (inputState 1 []))
        (Circuit.norm_run _ _) (fun y => (List.ofFn y).headD false)
    let countHeads : ℕ → PMF ℕ := fun n =>
      Fin.foldlM n (fun acc _ => flip.map fun b => if b then acc + 1 else acc) 0
    IsHybridQPTOn encUnary encUnary countHeads ∧
      (∀ n k, k ∈ (countHeads n).support → k ≤ n) ∧
      countHeads 0 = PMF.pure 0 := by
  intro flip countHeads
  let encStep := encProd encUnary (encProd encUnary encUnary)
  have hdec : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × List Bool => p.2.headD false)
      (encProd encStep encBits) encBool :=
    (ComputableInPolyTime.headD (encL := encBits) false).comp
      (ComputableInPolyTime.snd encStep encBits)
  have hflip : IsHybridQPTOn encStep encBool (fun _ => flip) :=
    IsHybridQPTOn.measureCircuitOut (width := fun _ => 1)
      (gates := fun _ => [⟨true, 0, []⟩]) (init := fun _ => [])
      (decode := fun _ bs => bs.headD false)
      (.const 1) (.const [GateCode.mk true 0 []]) (.const [])
      (fun _ => Nat.zero_le 1)
      (fun _ g hg => List.mem_singleton.mp hg ▸ ⟨Nat.zero_lt_one, rfl⟩)
      hdec
  have hstep : IsHybridQPTOn encStep encUnary
      (fun ⟨_, _, acc⟩ => flip.map fun b => if b then acc + 1 else acc) :=
    hflip.map_with (f := fun (p : ℕ × ℕ × ℕ) b => if b then p.2.2 + 1 else p.2.2) (by polytime)
  obtain ⟨hqpt, hinv⟩ := IsHybridQPTOn.finFoldlM_spec
    (initial := fun _ => PMF.pure 0) (count := fun n => n)
    (step := fun _ _ acc => flip.map fun b => if b then acc + 1 else acc)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0).isHybridQPTOn hstep
    (fun _ i k => k ≤ i)
    (fun _ s hs => by simp [(PMF.mem_support_pure_iff _ _).mp hs])
    (fun _ i k _ hk next hnext => by
      obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      split_ifs
      · exact Nat.add_le_add_right hk 1
      · exact Nat.le_succ_of_le hk)
    (size := fun n => n) (PolyBounded.of_forall_le 1 1 fun n => by simp)
    (fun n i k hi hk => by
      simp only [encUnary_apply, List.length_replicate]
      omega)
  refine ⟨hqpt.congr fun _ => PMF.pure_bind _ _, fun n k hk => hinv n k ?_, ?_⟩
  · rw [PMF.pure_bind]
    exact hk
  · simp [countHeads, PMF.monad_pure_eq_pure]

/-- Zero-width well-formed boundary and rejection of ill-formed circuit-sampling requests. -/
private example :
    (CircuitSampleRequest.mk 0 [] []).WellFormed ∧
    (CircuitSampleRequest.mk 0 [] []).sample = PMF.pure [] ∧
    ¬ (CircuitSampleRequest.mk 1 [⟨true, 1, []⟩] []).WellFormed ∧
    (CircuitSampleRequest.mk 1 [⟨true, 1, []⟩] []).sample = PMF.pure [] ∧
    ¬ (CircuitSampleRequest.mk 1 [] [true, false]).WellFormed ∧
    (CircuitSampleRequest.mk 1 [] [true, false]).sample = PMF.pure [] := by
  have h0 : (CircuitSampleRequest.mk 0 [] []).WellFormed := by
    simp [CircuitSampleRequest.WellFormed]
  have h1 : ¬ (CircuitSampleRequest.mk 1 [⟨true, 1, []⟩] []).WellFormed := by
    simp [CircuitSampleRequest.WellFormed, GateCode.WellFormed]
  have h2 : ¬ (CircuitSampleRequest.mk 1 [] [true, false]).WellFormed := by
    simp [CircuitSampleRequest.WellFormed]
  refine ⟨h0, ?_, h1, by simp [CircuitSampleRequest.sample, h1],
    h2, by simp [CircuitSampleRequest.sample, h2]⟩
  simp [CircuitSampleRequest.sample, h0, Circuit.run]

/-- Negative witness: exponential-length outputs are not `IsHybridQPTOn`. -/
private example :
    ¬ IsHybridQPTOn encUnary encBits (fun n => PMF.pure (List.replicate (2 ^ n) false)) := by
  intro h
  obtain ⟨c, d, hlen⟩ := h.length_le
  have hpoly : PolynomiallyBounded (fun n => c * (n + 1) ^ d) :=
    polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩
  obtain ⟨n, hn⟩ := hpoly.eventually_lt_two_pow.exists
  have hle := hlen n (List.replicate (2 ^ n) false) ((PMF.mem_support_pure_iff _ _).mpr rfl)
  simp only [encBits_apply, List.length_replicate, encUnary_apply] at hle
  omega

end
