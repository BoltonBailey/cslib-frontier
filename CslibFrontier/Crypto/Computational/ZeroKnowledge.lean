/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Crypto.Computational.GMW.Simulator
public import CslibFrontier.Crypto.Computational.GMW.Soundness -- shake: keep
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.View
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational zero-knowledge interactive proofs for NP

This module defines computational zero-knowledge interactive proofs (`ZKProof enc A soundness`)
bundling uniform `GenerableZeroKnowledge` only (zero knowledge restricted to `(instance, witness)`
families generated from `1^n` in deterministic polynomial time, #6044, rather than Goldreich's
auxiliary-input GMW zero knowledge of [Goldreich1998Fragments], Definition 4.3.8 and
Theorem 4.4.10, proved under nonuniform one-way functions in
`NonuniformOneWay.exists_zkProof_of_mem_NP`), alongside the separate general predicate
`AuxiliaryInputZeroKnowledge` over arbitrary polynomially bounded valid families. Goldreich,
Micali, and Wigderson [GoldreichMicaliWigderson1991] introduced zero-knowledge interactive proofs
for `NP` from bit commitments; here we construct the single-session masked-3SAT `ZKProof` system,
with soundness `1 / 3` and uniform `GenerableZeroKnowledge` (#6044), for `ThreeSAT` and for every
language Karp-reducible to it using Naor's bit commitment scheme [Naor1991]
(`CslibFrontier.Crypto.Computational.Commitment`). Sequential repetition to negligible soundness is
in `CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification`. The statements compare the
real view `zkRealView` with the simulator's output against distinguishers of type
`ZKDistinguisher`, both from `CslibFrontier.Crypto.Computational.ZeroKnowledge.View`.

### Protocol design and source credit

While the theorem that every language in `NP` has a computational zero-knowledge interactive proof
system from one-way functions is due to Goldreich, Micali, and Wigderson
[GoldreichMicaliWigderson1991] using Naor's commitment scheme [Naor1991], the concrete underlying
`ThreeSAT` protocol formalized in `CslibFrontier.Crypto.Computational.GMW` is a direct **3-copy
masked-3SAT truth-table commitment protocol** rather than GMW's original 3-coloring protocol:
each of 3 parallel copies commits to a random variable mask, the XOR-masked assignment, and the
8-entry masked truth table of each clause, and a random 3-bit challenge selects for each copy
whether to open the mask and full truth tables or the masked assignment and the active truth-table
entries.

### Restricted versus general auxiliary-input zero-knowledge and witness conventions

* **Restricted polynomial-time-generable zero-knowledge (`GenerableZeroKnowledge`,
  `ZKProof.zero_knowledge`, `ZKProof.generableZeroKnowledge`).**
  Matching the library's uniform strict-PPT cryptographic conventions
  (`ComputationallyIndistinguishable`), `GenerableZeroKnowledge` quantifies over uniform strict
  oracle PPT malicious verifiers `Vstar` (producing one efficient witness-free simulator `S` per
  `Vstar` before the choice of families) and deterministic polynomial-time-generable families of
  instances `a : ℕ → α`, valid witnesses `w : ℕ → List Bool` (`∀ n, isWitness (a n) (w n) = true`),
  and auxiliary inputs `z : ℕ → List Bool` (`ComputableInPolyTime · encUnary _`). Fixed-instance
  zero-knowledge (`ZKProof.zero_knowledge_const`) is an immediate corollary for constant
  families `fun _ => a` and `fun _ => w`.
* **General auxiliary-input zero-knowledge (`AuxiliaryInputZeroKnowledge`,
  `ZKProof.AuxiliaryInputZeroKnowledge`).**
  Quantifies over the same uniform strict oracle PPT malicious verifiers `Vstar` and chooses one
  efficient witness-free simulator `S` per `Vstar` before the choice of families, and then ranges
  over arbitrary polynomially bounded families of instances `a : ℕ → α`, valid witnesses
  `w : ℕ → List Bool`, verifier auxiliary inputs `z : ℕ → List Bool`, and distinguisher auxiliary
  inputs `z' : ℕ → List Bool` (`PolynomiallyBounded`), against all full-input uniform strict PPT
  distinguishers `adversary` charged for the complete encoded input `((1^n, (a n, z' n)), view)`.
  Every system satisfying `AuxiliaryInputZeroKnowledge` satisfies `GenerableZeroKnowledge`
  (`AuxiliaryInputZeroKnowledge.generableZeroKnowledge`), and lifts via the prefix-clock bridge in
  `CslibFrontier.Crypto.Computational.ZeroKnowledge.AuxClock` to unbounded auxiliary input
  (`UnboundedAuxiliaryInputZeroKnowledge`, `InstanceAuxiliaryInputZeroKnowledge`).
  As steps toward the GMW theorem, the GMW proof systems satisfy
  `ZKProof.AuxiliaryInputZeroKnowledge` under the advice-PRG premise `GMW.AdvicePRG`
  (`PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofOfReduction_of_advicePRG`,
  `PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofThreeSAT_of_advicePRG`, from
  `GMW.gmwView_negligible_of_advice_prg`). That premise is novel to this library: it follows from
  a nonuniform PRG (`NonuniformPRG.advicePRG`) and is not known to follow from a uniform PRG or
  one-way function. The library's GMW theorem is `NonuniformOneWay.exists_zkProof_of_mem_NP`.
* **Bundled witness relation (`ZKProof.isWitness`).** `ZKProof` bundles its own polynomial-time,
  polynomially balanced witness predicate `isWitness : α → List Bool → Bool` characterizing `A`
  (`mem_iff_exists_witness`, `polyBalanced_isWitness`), matching the witness-length requirement of
  `NP`. Every polynomially bounded yes-instance family therefore admits a polynomially bounded
  valid witness family (`ZKProof.exists_polynomiallyBounded_witness`), ruling out superpolynomially
  padded witness relations that would render bounded-witness zero knowledge vacuous. In
  `PseudorandomGenerator.singleZKProofOfReduction`, the bundled predicate
  `isWitness a w := decide (w.length = (encCNF (f a)).length) && ThreeSAT.verifier (f a, w)`
  checks a length-bounded `ThreeSAT` witness for the Karp-reduced formula `f a` rather than a
  witness for the original `NP` verifier of `A`.

## Main definitions

* `Cslib.Crypto.encProverStepInput`: input encoding for one stateful next-message step
  `((1^n, a, w), msg, state)` of an honest prover (with `(1^n, a, w)` encoded by
  `encInstanceAuxInput enc`).
* `Cslib.Crypto.ProverRealization`, `Cslib.Crypto.EfficientProver`: a uniform strict-PPT stateful
  next-message realization of an honest interactive prover, with polynomial-time initial state,
  uniform strict-PPT response step, polynomially bounded additive state growth, and online
  agreement with `zkRealView` against every verifier program.
* `Cslib.Crypto.GenerableZeroKnowledge`: uniform computational zero-knowledge over deterministic
  polynomial-time-generable instance, valid-witness, and auxiliary-input families.
* `Cslib.Crypto.AuxiliaryInputZeroKnowledge`,
  `Cslib.Crypto.ZKProof.AuxiliaryInputZeroKnowledge`: general auxiliary-input
  computational zero-knowledge over arbitrary polynomially bounded valid families against
  full-input uniform strict PPT distinguishers.
* `Cslib.Crypto.ZKProof`: an interactive proof system for a language `A` bundling a uniform strict
  oracle PPT verifier, an honest prover with a uniform strict-PPT stateful next-message
  realization (`EfficientProver`), perfect completeness, soundness `soundness n` against unbounded
  provers, and uniform `GenerableZeroKnowledge` only (#6044).
* `Cslib.Crypto.PseudorandomGenerator.singleZKProofOfReduction`,
  `Cslib.Crypto.PseudorandomGenerator.singleZKProofThreeSAT`: single-session masked-3SAT
  `ZKProof` builders with soundness `1 / 3` and uniform `GenerableZeroKnowledge` only (#6044) for
  any language Karp-reducible to `ThreeSAT` and for `ThreeSAT` itself.

## Main results

* `Cslib.Crypto.ProverRealization.isPPT_interact`,
  `Cslib.Crypto.ProverRealization.exists_reply_length_le`,
  `Cslib.Crypto.EfficientProver.exists_interact`,
  `Cslib.Crypto.EfficientProver.exists_reply_length_le`: every uniform strict-PPT stateful
  next-message prover has a uniform strict-PPT closed interaction with every `IsOraclePPTOn`
  verifier and polynomially bounded reply lengths.
* `Cslib.Crypto.AuxiliaryInputZeroKnowledge.generableZeroKnowledge`,
  `Cslib.Crypto.ZKProof.AuxiliaryInputZeroKnowledge.generableZeroKnowledge`:
  general auxiliary-input zero-knowledge implies poly-time-generable zero-knowledge.
* `Cslib.Crypto.ZKProof.isInteractiveProof`, `Cslib.Crypto.ZKProof.mem_IP`,
  `Cslib.Crypto.ZKProof.exists_polynomiallyBounded_witness`:
  every language with a `ZKProof` whose soundness bound is at most `1 / 3` at some security
  parameter belongs to `IP`, and every polynomially bounded yes-instance family admits a
  polynomially bounded valid witness family.
* `Cslib.Crypto.ZKProof.zero_knowledge_const`,
  `Cslib.Crypto.ZKProof.AuxiliaryInputZeroKnowledge.zero_knowledge_const`:
  fixed-instance computational zero-knowledge.
* `PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofOfReduction_of_advicePRG`,
  `PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofThreeSAT_of_advicePRG`:
  steps: general `AuxiliaryInputZeroKnowledge` for the single-session GMW proof systems under the
  advice-PRG premise `GMW.AdvicePRG`, which is novel to this library.

## References

* [O. Goldreich, S. Micali, A. Wigderson, *Proofs that Yield Nothing But Their Validity, or All
  Languages in NP Have Zero-Knowledge Proof Systems*][GoldreichMicaliWigderson1991]
* [M. Naor, *Bit Commitment Using Pseudorandomness*][Naor1991]
* [O. Goldreich, *Foundations of Cryptography* (1998 fragments, v2.03)][Goldreich1998Fragments],
  Definition 4.3.8 (pp. 151–152) and Theorem 4.4.10 (pp. 175–176).
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Complexity Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal ENNReal

/-! ### Uniform strict-PPT stateful next-message honest provers -/

/-- Input `((1ⁿ, a, w), msg, state)` of one step of a stateful next-message honest prover:
`(1ⁿ, a, w)` encoded by `encInstanceAuxInput enc` (with the witness `w` in the auxiliary-input
slot), the incoming verifier message `msg` as a bit word, and the internal state encoded by
`stateEncoding`. The prover input and message are framed; `state` is not. -/
abbrev encProverStepInput {α State : Type} (enc : α ↪ List Bool)
    (stateEncoding : State ↪ List Bool) :
    (ℕ × α × List Bool) × List Bool × State ↪ List Bool :=
  encProd (encInstanceAuxInput enc) (encProd encBits stateEncoding)

/-- A uniform strict-PPT stateful next-message realization of a family of interactive provers
`prover : ℕ → α → List Bool → Prover Unit`.

One uniform state type `State` with encoding `stateEncoding : State ↪ List Bool`, one deterministic
polynomial-time initial-state map `init`, and one uniform strict-PPT next-message function
`respond` realize `prover` online across all security parameters `n`, instances `a`, witnesses `w`,
and verifier programs `prog : FunctionOracleComp Unit (List Bool)`:
* `polyTime_init`: `init n a w` is deterministic polynomial-time in `(1^n, a, w)`.
* `isPPT_respond`: `respond n a w msg state` is uniform strict PPT in `((1^n, a, w), msg, state)`.
* `invariant_init`, `polyBounded_growth`, `preserve`: an invariant holds on `init n a w` and is
  preserved by every supported call of `respond`, growing the encoded state length by at most a
  `PolyBounded` amount `growth (n, a, w) msg` per message.
* `eval_interact`: running any verifier program `prog : FunctionOracleComp Unit (List Bool)`
  (not restricted to efficient verifiers) against `(init n a w, respond n a w)` has the exact
  output law `zkRealView (prover n a w) prog`.

Because `eval_interact` quantifies over arbitrary `prog` (including single-query programs that
return the full untruncated reply), this bounds prover reply lengths polynomially in `(1^n, a, w)`
and incoming messages (`ProverRealization.exists_reply_length_le`), fixes one uniform online PPT
prover before any verifier `Vstar`, and yields closed strict-PPT interaction against every
`IsOraclePPTOn` verifier (`ProverRealization.isPPT_interact`). -/
structure ProverRealization {α : Type} (enc : α ↪ List Bool)
    (prover : ℕ → α → List Bool → Prover Unit) where
  /-- Uniform internal state type of the realizing prover across all parameters and instances. -/
  State : Type
  /-- Bit-string encoding of the prover's internal state. -/
  stateEncoding : State ↪ List Bool
  /-- Initial prover state computed from `(n, a, w)`. -/
  init : ℕ → α → List Bool → State
  /-- Stateful next-message program answering verifier message `msg` from `state`. -/
  respond : ℕ → α → List Bool → List Bool → State → ProbComp (List Bool × State)
  /-- Reachable-state invariant preserved by every supported message step. -/
  invariant : ℕ × α × List Bool → State → Prop
  /-- Per-message additive bound on encoded state growth. -/
  growth : ℕ × α × List Bool → List Bool → ℕ
  /-- `init` is computable in deterministic polynomial time in `(1^n, a, w)`. -/
  polyTime_init :
    ComputableInPolyTime (fun (n, a, w) => init n a w)
      (encInstanceAuxInput enc) stateEncoding
  /-- `respond` is uniform strict PPT in `((1^n, a, w), msg, state)`. -/
  isPPT_respond :
    IsPPTOn (encProverStepInput enc stateEncoding) (encProd encBits stateEncoding)
      (fun ⟨⟨n, a, w⟩, msg, state⟩ => respond n a w msg state)
  /-- Every initial state satisfies the invariant. -/
  invariant_init : ∀ n a w, invariant (n, a, w) (init n a w)
  /-- The per-message additive state growth is polynomially bounded in `(1^n, a, w)` and `msg`. -/
  polyBounded_growth :
    PolyBounded (fun p : (ℕ × α × List Bool) × List Bool =>
      (encProd (encInstanceAuxInput enc) encBits p).length)
      (fun p => growth p.1 p.2)
  /-- Every supported step preserves the invariant and grows encoded state by at most `growth`. -/
  preserve : ∀ n a w msg state, invariant (n, a, w) state →
    ∀ result ∈ (ProbComp.eval (respond n a w msg state)).support,
      invariant (n, a, w) result.2 ∧
      (stateEncoding result.2).length ≤ (stateEncoding state).length + growth (n, a, w) msg
  /-- Online interaction with every verifier program `prog` matches `zkRealView`. -/
  eval_interact : ∀ n a w (prog : FunctionOracleComp Unit (List Bool)),
    ProbComp.eval
        (Prod.fst <$> (prog.runState fun q s => respond n a w q.2 s).run (init n a w)) =
      zkRealView (prover n a w) prog

namespace ProverRealization

variable {α : Type} {enc : α ↪ List Bool} {prover : ℕ → α → List Bool → Prover Unit}

/-- The closed online interaction program obtained by running `prog` against `R`. -/
noncomputable def interact (R : ProverRealization enc prover)
    (n : ℕ) (a : α) (w : List Bool) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp (List Bool) :=
  Prod.fst <$> (prog.runState fun q s => R.respond n a w q.2 s).run (R.init n a w)

/-- Running any uniform strict oracle PPT verifier against `R` online is uniform strict PPT in
`(1^n, a, w, z)`. -/
theorem isPPT_interact (R : ProverRealization enc prover)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z)) :
    IsPPTOn (encInstanceWitnessAuxInput enc) encBits
      (fun ⟨n, a, w, z⟩ => R.interact n a w (Vstar n a z)) := by
  have hhandler : IsPPTOn
      (encHandlerCall (encInstanceWitnessAuxInput enc) (encFinEnum Unit) R.stateEncoding)
      (encProd encBits R.stateEncoding)
      (fun ⟨⟨n, a, w, _⟩, req, state⟩ => R.respond n a w req.2 state) :=
    R.isPPT_respond.preprocess
      (prepare := fun (p : (ℕ × α × List Bool × List Bool) × (Unit × List Bool) × R.State) =>
        ((p.1.1, p.1.2.1, p.1.2.2.1), p.2.1.2, p.2.2))
      (by polytime [encHandlerCall, encProverStepInput, encInstanceWitnessAuxInput,
        encInstanceAuxInput])
  have hproj : ComputableInPolyTime
      (fun p : (ℕ × α × List Bool × List Bool) × List Bool =>
        ((p.1.1, p.1.2.1, p.1.2.2.1), p.2))
      (encProd (encInstanceWitnessAuxInput enc) encBits)
      (encProd (encInstanceAuxInput enc) encBits) := by
    polytime [encInstanceWitnessAuxInput, encInstanceAuxInput]
  exact (hV.run_interpret_preprocess_of_bounded_growth
    (Caller := ℕ × α × List Bool × List Bool) (operationEncoding := encFinEnum Unit)
    (stateEncoding := R.stateEncoding)
    (handler := fun p req s => R.respond p.1 p.2.1 p.2.2.1 req.2 s)
    (prepare := fun p => (p.1, p.2.1, p.2.2.2))
    (initial := fun p => R.init p.1 p.2.1 p.2.2.1)
    (growth := fun p msg => R.growth (p.1, p.2.1, p.2.2.1) msg)
    (by polytime [encInstanceWitnessAuxInput, encInstanceAuxInput]) hhandler
    (R.polyTime_init.comp (encIn := encInstanceWitnessAuxInput enc)
      (g := fun p : ℕ × α × List Bool × List Bool => (p.1, p.2.1, p.2.2.1))
      (by polytime [encInstanceWitnessAuxInput, encInstanceAuxInput]))
    (fun p s => R.invariant (p.1, p.2.1, p.2.2.1) s)
    (fun p => R.invariant_init p.1 p.2.1 p.2.2.1)
    (R.polyBounded_growth.comp hproj.polyBounded_length)
    (fun p req s hs res hres => R.preserve p.1 p.2.1 p.2.2.1 req.2 s hs res hres)).map
    (ComputableInPolyTime.fst encBits R.stateEncoding)

/-- Every first-round reply in the support of a `ProverRealization` has length polynomially bounded
in `(1^n, a, w)` and the incoming verifier message `msg`. -/
theorem exists_reply_length_le (R : ProverRealization enc prover) :
    ∃ c d : ℕ, ∀ n a w msg, ∀ reply ∈
      (zkRealView (prover n a w) (ProbOracleComp.query ((), msg))).support,
      reply.length ≤ c * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1) ^ d := by
  have hinit := R.polyTime_init
  have hstep : IsPPTOn (encProd (encInstanceAuxInput enc) encBits)
      (encProd encBits R.stateEncoding)
      (fun ⟨⟨n, a, w⟩, msg⟩ => R.respond n a w msg (R.init n a w)) :=
    R.isPPT_respond.preprocess
      (prepare := fun (p : (ℕ × α × List Bool) × List Bool) =>
        (p.1, p.2, R.init p.1.1 p.1.2.1 p.1.2.2))
      (by polytime [encProverStepInput])
  obtain ⟨c, d, hlen⟩ := hstep.length_le
  refine ⟨c * 2 ^ d, d, fun n a w msg reply hreply => ?_⟩
  rw [← R.eval_interact n a w (ProbOracleComp.query ((), msg)),
    ProbOracleComp.runState_query, ProbComp.eval_map, PMF.mem_support_map_iff] at hreply
  obtain ⟨⟨reply', st⟩, hmem, rfl⟩ := hreply
  have hb := hlen ((n, a, w), msg) (reply', st) hmem
  have hin : (encProd (encInstanceAuxInput enc) encBits ((n, a, w), msg)).length + 1 ≤
      2 * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1) := by
    enc_len
  have hmul : c * ((encProd (encInstanceAuxInput enc) encBits ((n, a, w), msg)).length + 1) ^ d ≤
      c * 2 ^ d * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1) ^ d := by
    calc c * ((encProd (encInstanceAuxInput enc) encBits ((n, a, w), msg)).length + 1) ^ d
        ≤ c * (2 * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1)) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hin d)
      _ = c * 2 ^ d * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1) ^ d := by
          rw [Nat.mul_pow, ← Nat.mul_assoc]
  exact (show reply'.length ≤ (encProd encBits R.stateEncoding (reply', st)).length by
    enc_len).trans (hb.trans hmul)

/-- Precompose a `ProverRealization` with a polynomial-time witness transformation `g`. -/
noncomputable def compWitness (R : ProverRealization enc prover) {g : α × List Bool → List Bool}
    (hg : ComputableInPolyTime g (encProd enc encBits) encBits) :
    ProverRealization enc (fun n a w => prover n a (g (a, w))) where
  State := R.State
  stateEncoding := R.stateEncoding
  init n a w := R.init n a (g (a, w))
  respond n a w msg state := R.respond n a (g (a, w)) msg state
  invariant := fun (n, a, w) state => R.invariant (n, a, g (a, w)) state
  growth := fun (n, a, w) msg => R.growth (n, a, g (a, w)) msg
  polyTime_init := R.polyTime_init.comp
    (by polytime [encInstanceAuxInput] : ComputableInPolyTime
      (fun (n, a, w) => (n, a, g (a, w)))
      (encInstanceAuxInput enc) (encInstanceAuxInput enc))
  isPPT_respond := R.isPPT_respond.preprocess
    (prepare := fun (((n, a, w), msg, s) : (ℕ × α × List Bool) × List Bool × R.State) =>
      ((n, a, g (a, w)), msg, s))
    (by polytime [encProverStepInput, encInstanceAuxInput])
  invariant_init n a w := R.invariant_init n a (g (a, w))
  polyBounded_growth := by
    have hmap : ComputableInPolyTime
        (fun (((n, a, w), msg) : (ℕ × α × List Bool) × List Bool) =>
          ((n, a, g (a, w)), msg))
        (encProd (encInstanceAuxInput enc) encBits)
        (encProd (encInstanceAuxInput enc) encBits) := by
      polytime [encInstanceAuxInput]
    exact R.polyBounded_growth.comp hmap.polyBounded_length
  preserve n a w msg state hs res hres := R.preserve n a (g (a, w)) msg state hs res hres
  eval_interact n a w prog := R.eval_interact n a (g (a, w)) prog

end ProverRealization

/-- A family of interactive provers `prover : ℕ → α → List Bool → Prover Unit` is **efficient**
when it admits a uniform strict-PPT stateful next-message realization (`ProverRealization`). -/
def EfficientProver {α : Type} (enc : α ↪ List Bool)
    (prover : ℕ → α → List Bool → Prover Unit) : Prop :=
  Nonempty (ProverRealization enc prover)

namespace EfficientProver

variable {α : Type} {enc : α ↪ List Bool} {prover : ℕ → α → List Bool → Prover Unit}

/-- An `EfficientProver` yields a single online closed interaction program `interact` matching
`zkRealView` on every verifier program and running in uniform strict PPT against every
`IsOraclePPTOn` verifier `Vstar`. -/
theorem exists_interact (h : EfficientProver enc prover) :
    ∃ interact : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool) → ProbComp (List Bool),
      (∀ n a w prog, ProbComp.eval (interact n a w prog) = zkRealView (prover n a w) prog) ∧
      ∀ Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool),
        IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
        IsPPTOn (encInstanceWitnessAuxInput enc) encBits
          (fun ⟨n, a, w, z⟩ => interact n a w (Vstar n a z)) :=
  let ⟨R⟩ := h
  ⟨R.interact, R.eval_interact, fun _ hV => R.isPPT_interact hV⟩

/-- Every first-round reply of an `EfficientProver` has length polynomially bounded in
`(1^n, a, w)` and the incoming verifier message. -/
theorem exists_reply_length_le (h : EfficientProver enc prover) :
    ∃ c d : ℕ, ∀ n a w msg, ∀ reply ∈
      (zkRealView (prover n a w) (ProbOracleComp.query ((), msg))).support,
      reply.length ≤ c * ((encInstanceAuxInput enc (n, a, w)).length + msg.length + 1) ^ d :=
  let ⟨R⟩ := h
  R.exists_reply_length_le

/-- Precomposing an `EfficientProver` with a polynomial-time witness map preserves
`EfficientProver`. -/
theorem compWitness (h : EfficientProver enc prover) {g : α × List Bool → List Bool}
    (hg : ComputableInPolyTime g (encProd enc encBits) encBits) :
    EfficientProver enc (fun n a w => prover n a (g (a, w))) :=
  let ⟨R⟩ := h
  ⟨R.compWitness hg⟩

/-- A constant-reply prover `fun _ _ _ => Prover.const reply` is an `EfficientProver`. -/
theorem const (reply : List Bool) :
    EfficientProver enc (fun _ _ _ => Prover.const reply) :=
  ⟨{ State := Unit
     stateEncoding := encFinEnum Unit
     init := fun _ _ _ => ()
     respond := fun _ _ _ _ s => pure (reply, s)
     invariant := fun _ _ => True
     growth := fun _ _ => 0
     polyTime_init := ComputableInPolyTime.const ()
     isPPT_respond := ((ComputableInPolyTime.const reply).prod
       ((ComputableInPolyTime.snd encBits (encFinEnum Unit)).comp
         (ComputableInPolyTime.snd (encInstanceAuxInput enc) _))).isPPTOn
     invariant_init := fun _ _ _ => trivial
     polyBounded_growth := .const 0
     preserve := fun _ _ _ _ _ _ res hres => by
       supp_cases hres
       exact ⟨trivial, Nat.le_add_right _ _⟩
     eval_interact := fun _ _ _ prog => by
       rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
       rfl }⟩

end EfficientProver

/-! ### Restricted versus general auxiliary-input zero-knowledge predicates -/

/-- Uniform computational zero-knowledge restricted to `(instance, witness)` and auxiliary-input
families generated from `1^n` in deterministic polynomial time (#6044), rather than auxiliary-input
zero knowledge over arbitrary inputs ([Goldreich1998Fragments], Definition 4.3.8).
For every uniform strict oracle PPT malicious verifier `Vstar` (taking security parameter `n`,
instance `a`, and auxiliary input `z`, charged for the complete encoded input `(1^n, (a, z))`),
there exists a single uniform strict PPT witness-free simulator `S` (chosen before the families and
charged for `(1^n, (a, z))`) whose output ensemble is computationally indistinguishable from the
real interaction output across all deterministic polynomial-time-generable families of instances
`a : ℕ → α`, valid witnesses `w : ℕ → List Bool` (`∀ n, isWitness (a n) (w n) = true`), and
auxiliary inputs `z : ℕ → List Bool` (`ComputableInPolyTime · encUnary _`).

This notion is novel to this library, and incomparable with [Goldreich1998Fragments],
Definition 4.3.8, pp. 151–152. It is weaker in ranging only over families generated from `1^n` in
deterministic polynomial time, where the source quantifies over all instances, witnesses and
auxiliary inputs; the distinguisher receives only `n` and a sample, from which it can compute those
families itself. It is stronger in decoupling the security parameter from the instance, as
`AuxiliaryInputZeroKnowledge` does: every party runs in time polynomial in `n` and the gap is
negligible in `n`, so on generable instances much shorter than `n` the prover must withstand
verifiers and distinguishers that run in time superpolynomial in the instance length.

*Relation to standard assumptions.* It follows from `AuxiliaryInputZeroKnowledge`
(`AuxiliaryInputZeroKnowledge.generableZeroKnowledge`). Unlike that notion, it is not shown to
imply the library's instance-indexed form of Definition 4.3.8,
`InstanceAuxiliaryInputZeroKnowledge`, since it covers only generable families.

*Why it is plausible.* Every `ZKProof` carries it, and
`OneWay.exists_generableZKProof_of_mem_NP` builds a `ZKProof` with uniform `GenerableZeroKnowledge`
only (#6044; auxiliary-input GMW is `NonuniformOneWay.exists_zkProof_of_mem_NP`) for every language
in NP from any uniform one-way function. -/
def GenerableZeroKnowledge {α : Type} (enc : α ↪ List Bool)
    (prover : ℕ → α → List Bool → Prover Unit)
    (isWitness : α → List Bool → Bool) : Prop :=
  ∀ Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool),
    IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
    ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
      IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
      ∀ (a : ℕ → α) (w z : ℕ → List Bool),
        ComputableInPolyTime a encUnary enc →
        ComputableInPolyTime w encUnary encBits →
        ComputableInPolyTime z encUnary encBits →
        (∀ n, isWitness (a n) (w n) = true) →
        ComputationallyIndistinguishable
          (fun n => zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
          (fun n => ProbComp.eval (S n (a n) (z n)))

/-- **General auxiliary-input computational zero-knowledge for arbitrary polynomially bounded
valid families.**
For every uniform strict oracle PPT malicious verifier `Vstar` (charged for its complete encoded
input `(1^n, (a, z))`), there exists a single uniform strict PPT witness-free simulator `S`
(chosen before the families and distinguisher, charged for `(1^n, (a, z))`) such that for all
arbitrary polynomially bounded families of instances `a : ℕ → α`, valid witnesses
`w : ℕ → List Bool` (`∀ n, isWitness (a n) (w n) = true`), verifier auxiliary inputs
`z : ℕ → List Bool`, and distinguisher auxiliary inputs `z' : ℕ → List Bool`, and for every
uniform strict PPT distinguisher `adversary` (charged for its complete encoded input
`((1^n, (a, z')), view)`), the distinguishing advantage between the real interaction view and the
simulated view is negligible.

This notion is novel to this library. It strengthens [Goldreich1998Fragments], Definition 4.3.8,
pp. 151–152, which compares, as here, the malicious verifier's output with the simulator's, in two
ways.
* The distinguisher's auxiliary input `z'` is chosen independently of the verifier's `z`, while the
  verifier is clocked in, and may read, all of `z`. The source gives the distinguisher the
  verifier's `z` (p. 152), the case `z' = z` here. It obtains independent advice for the
  distinguisher only by hiding it in a padding of `z` that the verifier and simulator, clocked in
  `|x|`, cannot reach (pp. 152–153), and that fails for a verifier that reads all of `z`.
* The security parameter is decoupled from the instance. The source indexes its ensembles by the
  instance `x`, admits auxiliary inputs of every length, clocks the verifier, simulator and
  distinguisher in `|x|` alone and measures the gap in `|x|`. Here every party also receives `n` in
  unary, the instances, witnesses and auxiliary inputs are polynomially bounded families indexed
  by `n` and clocked as part of the input, and the gap is negligible in `n`. So on instances much
  shorter than `n`, the prover must withstand verifiers and distinguishers that run in time
  superpolynomial in `|x|`.

The prover's private input ranges over valid witnesses (`isWitness`), where the source's ranges
over every string with which the prover meets the completeness condition. That weakens the notion
but does not offset the two strengthenings.

*Relation to standard assumptions.* It implies the library's instance-indexed form,
`InstanceAuxiliaryInputZeroKnowledge`, which follows the source's indexing, clocks and
distinguisher input, with the prover's security parameter set to `|x|`
(`AuxiliaryInputZeroKnowledge.instanceAuxiliaryInputZeroKnowledge`). It also implies
`UnboundedAuxiliaryInputZeroKnowledge` and `GenerableZeroKnowledge`.

*Why it is plausible.* From any nonuniformly one-way function, the library's
Goldreich–Micali–Wigderson theorem `NonuniformOneWay.exists_zkProof_of_mem_NP` builds a proof
system with this property for every language in NP. Its commitments use generator seeds of length
`n + 7`, set by the security parameter rather than by the instance. -/
def AuxiliaryInputZeroKnowledge {α : Type} (enc : α ↪ List Bool)
    (prover : ℕ → α → List Bool → Prover Unit)
    (isWitness : α → List Bool → Bool) : Prop :=
  ∀ Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool),
    IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
    ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
      IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
      ∀ (a : ℕ → α) (w z z' : ℕ → List Bool),
        PolynomiallyBounded (fun n => (enc (a n)).length) →
        PolynomiallyBounded (fun n => (w n).length) →
        PolynomiallyBounded (fun n => (z n).length) →
        PolynomiallyBounded (fun n => (z' n).length) →
        (∀ n, isWitness (a n) (w n) = true) →
        ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
          Negligible (fun n => Game.advantage
            (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
              (adversary n (a n) (z' n)))
            (distinguishingGame (ProbComp.eval (S n (a n) (z n))) (adversary n (a n) (z' n))))

/-- General auxiliary-input zero-knowledge implies poly-time-generable zero-knowledge.
Every deterministic polynomial-time-generable family has polynomially bounded encoded output length,
and every unary-indexed `ComputationallyIndistinguishable` distinguisher lifts to a full-input
distinguisher by ignoring the extra `(a, z)` component. -/
theorem AuxiliaryInputZeroKnowledge.generableZeroKnowledge {α : Type} {enc : α ↪ List Bool}
    {prover : ℕ → α → List Bool → Prover Unit} {isWitness : α → List Bool → Bool}
    (h : AuxiliaryInputZeroKnowledge enc prover isWitness) :
    GenerableZeroKnowledge enc prover isWitness := by
  intro Vstar hV
  obtain ⟨S, hS_ppt, hS_zk⟩ := h Vstar hV
  refine ⟨S, hS_ppt, fun a w z ha hw hz hw_sat adversary hadversary => ?_⟩
  have hz_poly := ((encoding_length encBits).comp hz).polynomiallyBounded
  exact hS_zk a w z z (((encoding_length enc).comp ha).polynomiallyBounded)
    (((encoding_length encBits).comp hw).polynomiallyBounded) hz_poly hz_poly hw_sat
    (fun n _ _ view => adversary n view) (hadversary.preprocess (by fun_prop) (by fun_prop))

/-- Under `GenerableZeroKnowledge`, any full-input uniform strict PPT distinguisher
`adversary n (a n) (z n)` also has negligible distinguishing advantage on deterministic
polynomial-time-generable families `a, w, z`, since `(a n, z n)` can be recomputed from `1^n`. -/
theorem GenerableZeroKnowledge.advantage_negligible {α : Type} {enc : α ↪ List Bool}
    {prover : ℕ → α → List Bool → Prover Unit} {isWitness : α → List Bool → Bool}
    (h : GenerableZeroKnowledge enc prover isWitness)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z)) :
    ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
      IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
      ∀ (a : ℕ → α) (w z : ℕ → List Bool),
        ComputableInPolyTime a encUnary enc →
        ComputableInPolyTime w encUnary encBits →
        ComputableInPolyTime z encUnary encBits →
        (∀ n, isWitness (a n) (w n) = true) →
        ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
          Negligible (fun n => Game.advantage
            (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
              (adversary n (a n) (z n)))
            (distinguishingGame (ProbComp.eval (S n (a n) (z n))) (adversary n (a n) (z n)))) := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := h Vstar hV
  exact ⟨S, hS_ppt, fun a w z ha hw hz hw_sat adversary hadversary =>
    hS_zk a w z ha hw hz hw_sat (fun n view => adversary n (a n) (z n) view)
      (hadversary.preprocess (input := encProd encUnary encBits)
        (prepare := fun p => ((p.1, a p.1, z p.1), p.2)) (by fun_prop))⟩

/-! ### Bundled computational zero-knowledge proof systems -/

/-- Interactive proof system for a language `A : Set α` (with instance encoding
`enc : α ↪ List Bool`), indexed by a security parameter `n : ℕ`, with soundness bound
`soundness : ℕ → ENNReal`, bundling uniform `GenerableZeroKnowledge` only (#6044; general
auxiliary-input zero knowledge over arbitrary inputs, cf. [Goldreich1998Fragments],
Definition 4.3.8, is stated separately as `ZKProof.AuxiliaryInputZeroKnowledge`).
The single-session masked-3SAT builders have `soundness := fun _ => 1 / 3`; sequential repetition
gives `fun n => (1 / 3) ^ (k n)`
(`CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification`).

* `verifier n a`: the honest verifier's interactive program on security parameter `n` and
  instance `a`, certified uniform strict oracle PPT in `(1^n, a)` by `isOraclePPT_verifier`.
* `prover n a w`: the honest prover strategy on security parameter `n`, instance `a`, and
  witness `w`, certified by `efficient_prover` (`EfficientProver`, a uniform strict-PPT stateful
  next-message realization with polynomially bounded additive state growth and online agreement
  with `zkRealView` on every verifier program).
* `isWitness a w`: the bundled polynomial-time, polynomially balanced witness predicate
  characterizing membership in `A` (`mem_iff_exists_witness`, `polyBalanced_isWitness`), so every
  valid witness has length at most a polynomial in `(enc a).length`. When constructed via a Karp
  reduction `f : α → CNF ℕ` to `ThreeSAT` (`PseudorandomGenerator.singleZKProofOfReduction`),
  `isWitness a w` is `decide (w.length = (encCNF (f a)).length) && ThreeSAT.verifier (f a, w)`,
  checking a length-bounded `ThreeSAT` witness for `f a`.
* `complete` and `sound`: completeness `1` for valid witnesses and soundness error at most
  `soundness n` against all computationally unbounded stateful provers `P : Prover Unit`.
* `zero_knowledge`: **uniform zero-knowledge with poly-time-generable families**
  (`GenerableZeroKnowledge enc prover isWitness`). For every uniform strict oracle PPT malicious
  verifier `Vstar` (taking security parameter `n`, instance `a`, and auxiliary input `z`), there is
  a uniform strict PPT simulator `S` (taking `(1^n, a, z)` without any witness) whose output
  ensemble is computationally indistinguishable from the real interaction output across all
  deterministic polynomial-time-generable families of instances `a : ℕ → α`, valid witnesses
  `w : ℕ → List Bool`, and auxiliary inputs `z : ℕ → List Bool`
  (`ComputableInPolyTime · encUnary _`). The stronger general auxiliary-input property over
  arbitrary polynomially bounded valid families is stated separately as
  `ZKProof.AuxiliaryInputZeroKnowledge`. -/
structure ZKProof {α : Type} (enc : α ↪ List Bool) (A : Set α) (soundness : ℕ → ENNReal) where
  /-- The honest verifier, indexed by security parameter `n` and instance `a`. -/
  verifier : ℕ → α → FunctionOracleComp Unit Bool
  /-- The honest prover strategy, taking security parameter `n`, instance `a`, and witness `w`. -/
  prover : ℕ → α → List Bool → Prover Unit
  /-- The polynomial-time witness check used by the honest prover. -/
  isWitness : α → List Bool → Bool
  /-- `isWitness` is computable in plain polynomial time. -/
  polyTime_isWitness :
    ComputableInPolyTime (fun p : α × List Bool => isWitness p.1 p.2)
      (encProd enc encBits) encBool
  /-- `isWitness` is polynomially balanced: every valid witness `w` for `a` has length at most a
  polynomial in `(enc a).length`. -/
  polyBalanced_isWitness :
    PolyBalanced enc {p : α × List Bool | isWitness p.1 p.2 = true}
  /-- `a ∈ A` if and only if some witness `w` satisfies `isWitness a w = true`. -/
  mem_iff_exists_witness : ∀ a, a ∈ A ↔ ∃ w, isWitness a w = true
  /-- The honest verifier is uniform strict oracle PPT in `(1^n, a)`. -/
  isOraclePPT_verifier :
    IsOraclePPTOn (encProd encUnary enc) encBool (fun p : ℕ × α => verifier p.1 p.2)
  /-- The honest prover admits a uniform strict-PPT stateful next-message realization. -/
  efficient_prover : EfficientProver enc prover
  /-- Perfect completeness: for every valid witness `w` of `a`, the honest prover convinces the
  honest verifier with probability `1`. -/
  complete : ∀ n a w, isWitness a w = true → acceptProb (verifier n a) (prover n a w) = 1
  /-- Soundness: for every `a ∉ A` and every computationally unbounded stateful prover `P`, the
  verifier accepts with probability at most `soundness n`. -/
  sound : ∀ n, ∀ a ∉ A, ∀ P : Prover Unit, acceptProb (verifier n a) P ≤ soundness n
  /-- Uniform computational zero-knowledge with poly-time-generable auxiliary input against all
  uniform strict oracle PPT malicious verifiers, quantified over polynomial-time-generable
  families of instances `a`, valid witnesses `w`, and auxiliary inputs `z`. -/
  zero_knowledge : GenerableZeroKnowledge enc prover isWitness

namespace ZKProof

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {soundness soundness' : ℕ → ENNReal}

/-- Weaken the soundness bound of a `ZKProof` along a pointwise inequality. -/
def mono (zk : ZKProof enc A soundness) (hle : ∀ n, soundness n ≤ soundness' n) :
    ZKProof enc A soundness' :=
  { zk with sound := fun n a ha P => (zk.sound n a ha P).trans (hle n) }

/-- Named projection for the restricted polynomial-time-generable zero-knowledge property bundled by
`ZKProof`. -/
theorem generableZeroKnowledge (zk : ZKProof enc A soundness) :
    GenerableZeroKnowledge enc zk.prover zk.isWitness :=
  zk.zero_knowledge

/-- General auxiliary-input computational zero-knowledge for a bundled `ZKProof` system, ranging
over arbitrary polynomially bounded instance, valid-witness, and auxiliary-input families:
`Cslib.Crypto.AuxiliaryInputZeroKnowledge` for the bundled prover and witness predicate.

Like that notion, this one is novel to this library: it strengthens [Goldreich1998Fragments],
Definition 4.3.8, pp. 151–152, by giving the distinguisher an auxiliary input independent of the
verifier's and by decoupling the security parameter from the instance. It implies the bundled
instance-indexed form `ZKProof.InstanceAuxiliaryInputZeroKnowledge`, which follows the source's
indexing (`ZKProof.AuxiliaryInputZeroKnowledge.instanceAuxiliaryInputZeroKnowledge`). It is
plausible because the library's Goldreich–Micali–Wigderson theorem
`NonuniformOneWay.exists_zkProof_of_mem_NP` builds systems with this property for every language in
NP from any nonuniformly one-way function. -/
def AuxiliaryInputZeroKnowledge (zk : ZKProof enc A soundness) : Prop :=
  Cslib.Crypto.AuxiliaryInputZeroKnowledge enc zk.prover zk.isWitness

/-- General auxiliary-input zero-knowledge for `zk` implies the bundled restricted
`GenerableZeroKnowledge` guarantee. -/
theorem AuxiliaryInputZeroKnowledge.generableZeroKnowledge {zk : ZKProof enc A soundness}
    (h : zk.AuxiliaryInputZeroKnowledge) :
    GenerableZeroKnowledge enc zk.prover zk.isWitness :=
  Cslib.Crypto.AuxiliaryInputZeroKnowledge.generableZeroKnowledge h

/-- Fixed-instance auxiliary-input zero-knowledge under `zk.AuxiliaryInputZeroKnowledge`: for any
fixed instance `a`, valid witness `w`, and arbitrary polynomially bounded auxiliary-input family
`z : ℕ → List Bool`, the real and simulated views have negligible distinguishing advantage against
every full-input uniform strict PPT distinguisher. -/
theorem AuxiliaryInputZeroKnowledge.zero_knowledge_const {zk : ZKProof enc A soundness}
    (h : zk.AuxiliaryInputZeroKnowledge)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z)) :
    ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
      IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
      ∀ a w (z : ℕ → List Bool),
        zk.isWitness a w = true →
        PolynomiallyBounded (fun n => (z n).length) →
        ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
          Negligible (fun n => Game.advantage
            (distinguishingGame (zkRealView (zk.prover n a w) (Vstar n a (z n)))
              (adversary n a (z n)))
            (distinguishingGame (ProbComp.eval (S n a (z n))) (adversary n a (z n)))) := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := h Vstar hV
  exact ⟨S, hS_ppt, fun a w z hw hz adversary hadv =>
    hS_zk (fun _ => a) (fun _ => w) z z (.const _) (.const _) hz hz (fun _ => hw) adversary hadv⟩

/-- At any security parameter `n`, the honest verifier of a `ZKProof` is an interactive proof for
`A` with completeness `2 / 3` and soundness `soundness n`. -/
theorem isInteractiveProof (zk : ZKProof enc A soundness) (n : ℕ) :
    IsInteractiveProof (zk.verifier n) A (2 / 3) (soundness n) where
  complete a ha := by
    obtain ⟨w, hw⟩ := (zk.mem_iff_exists_witness a).mp ha
    refine ⟨zk.prover n a w, ?_⟩
    rw [zk.complete n a w hw]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  sound a ha P := zk.sound n a ha P

/-- Any `ZKProof` whose soundness bound is at most `1 / 3` at some security parameter `n` places
`A ∈ IP enc`. -/
theorem mem_IP (zk : ZKProof enc A soundness) (h : ∃ n, soundness n ≤ 1 / 3) :
    A ∈ IP enc := by
  obtain ⟨n, hn⟩ := h
  have hV := zk.isOraclePPT_verifier
  exact ⟨zk.verifier n, by fun_prop, ⟨(zk.isInteractiveProof n).complete,
    fun a ha P => (zk.sound n a ha P).trans hn⟩⟩

/-- Any polynomially bounded family of yes-instances `a : ℕ → α` (`∀ n, a n ∈ A`) admits a
polynomially bounded family of valid witnesses `w : ℕ → List Bool` for `zk`. -/
theorem exists_polynomiallyBounded_witness (zk : ZKProof enc A soundness)
    {a : ℕ → α} (ha_mem : ∀ n, a n ∈ A)
    (ha_poly : PolynomiallyBounded (fun n => (enc (a n)).length)) :
    ∃ w : ℕ → List Bool,
      PolynomiallyBounded (fun n => (w n).length) ∧
      ∀ n, zk.isWitness (a n) (w n) = true := by
  obtain ⟨q, hq_poly, hq_le⟩ := zk.polyBalanced_isWitness
  choose w hw using fun n => (zk.mem_iff_exists_witness (a n)).mp (ha_mem n)
  exact ⟨w, PolynomiallyBounded.mono_of_le (hq_poly.comp ha_poly)
    fun n => hq_le (a n, w n) (hw n), hw⟩

/-- Fixed-instance computational zero-knowledge: for every fixed instance `a` and valid witness `w`
(`zk.isWitness a w = true`), and every polynomial-time auxiliary input family `z : ℕ → List Bool`,
the real interaction output and simulator output are computationally indistinguishable. -/
theorem zero_knowledge_const (zk : ZKProof enc A soundness)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z)) :
    ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
      IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
      ∀ a w (z : ℕ → List Bool),
        zk.isWitness a w = true →
        ComputableInPolyTime z encUnary encBits →
        ComputationallyIndistinguishable
          (fun n => zkRealView (zk.prover n a w) (Vstar n a (z n)))
          (fun n => ProbComp.eval (S n a (z n))) := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := zk.zero_knowledge Vstar hV
  exact ⟨S, hS_ppt, fun a w z hw hz =>
    hS_zk (fun _ => a) (fun _ => w) z (const a)
      (const w) hz (fun _ => hw)⟩

end ZKProof

/-! ### Single-session masked-3SAT `ZKProof` builders -/

/-- Stateful next-message `ProbComp` realization of `GMW.gmwProver`. -/
private noncomputable def gmwProverStep (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w msg : List Bool) (state : GMW.TwoRoundState × Option GMW.ProverCoins) :
    ProbComp (List Bool × (GMW.TwoRoundState × Option GMW.ProverCoins)) :=
  if state.2.isNone then
    (fun coins =>
      let step := GMW.twoRoundStep (GMW.honestReply1 generator m φ coins)
        (GMW.honestReply2 s φ coins) msg state.1
      (step.1, (step.2, some coins))) <$> GMW.sampleHonestCoins s φ w
  else
    let coins := state.2.getD ⟨[], []⟩
    let step := GMW.twoRoundStep (GMW.honestReply1 generator m φ coins)
      (GMW.honestReply2 s φ coins) msg state.1
    pure (step.1, (step.2, state.2))

private theorem eval_gmwProverStep (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (q : Unit × List Bool)
    (state : GMW.TwoRoundState × Option GMW.ProverCoins) :
    ProbComp.eval (gmwProverStep generator s m φ w q.2 state) =
      (GMW.gmwProver generator s m φ w).respond q state := by
  rcases state with ⟨st, _ | coins⟩ <;> simp [gmwProverStep, GMW.gmwProver]

section GMWRealization

open scoped GMW

@[local fun_prop]
private theorem computableInPolyTime_gmwTwoRoundStep {β : Type} {input : β ↪ List Bool}
    {generator : List Bool → List Bool} {s m : β → ℕ} {φ : β → CNF ℕ}
    {coins : β → GMW.ProverCoins} {msg : β → List Bool} {st : β → GMW.TwoRoundState}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hφ : ComputableInPolyTime φ input encCNF)
    (hcoins : ComputableInPolyTime coins input GMW.encProverCoins)
    (hmsg : ComputableInPolyTime msg input encBits)
    (hst : ComputableInPolyTime st input GMW.encTwoRoundState) :
    ComputableInPolyTime
      (fun b => GMW.twoRoundStep (GMW.honestReply1 generator (m b) (φ b) (coins b))
        (GMW.honestReply2 (s b) (φ b) (coins b)) (msg b) (st b))
      input (encProd encBits GMW.encTwoRoundState) := by
  polytime [GMW.twoRoundStep]

/-- The honest single-session GMW prover `GMW.gmwProver` admits a uniform strict-PPT stateful
next-message realization (`EfficientProver`). -/
theorem efficientProver_gmwProver {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF) :
    EfficientProver enc (fun n a w =>
      GMW.gmwProver generator (n + 7) (length (n + 7)) (f a) w) := by
  have _ := PRG.polyTime_length hg hlen
  have hsample : IsPPTOn (encInstanceAuxInput enc) GMW.encProverCoins
      (fun p : ℕ × α × List Bool => GMW.sampleHonestCoins (p.1 + 7) (f p.2.1) p.2.2) := by
    realize_ppt [encInstanceAuxInput]
  obtain ⟨c_s, d_s, hcoins_len⟩ := hsample.length_le
  have htwo_len (st : GMW.TwoRoundState) (h1 : st.round ≤ 2) (h2 : st.challenge.length = 3) :
      (GMW.encTwoRoundState st).length ≤ 9 := by
    enc_len [GMW.encTwoRoundState_apply, GMW.encTwoRoundStateFields, h2]
  have htwo_step (r1 r2 : List Bool → List Bool) (msg : List Bool) (st : GMW.TwoRoundState)
      (h1 : st.round ≤ 2) (h2 : st.challenge.length = 3) :
      (GMW.twoRoundStep r1 r2 msg st).2.round ≤ 2 ∧
        (GMW.twoRoundStep r1 r2 msg st).2.challenge.length = 3 := by
    dsimp only [GMW.twoRoundStep]
    split_ifs
    · exact ⟨Nat.le_succ 1, h2⟩
    · exact ⟨le_rfl, BitString.length_listRow 3 0 msg⟩
    · exact ⟨h1, h2⟩
  have hstep_ppt : IsPPTOn
      (encProverStepInput enc (encProd GMW.encTwoRoundState (encSilentOption GMW.encProverCoins)))
      (encProd encBits (encProd GMW.encTwoRoundState (encSilentOption GMW.encProverCoins)))
      (fun ⟨⟨n, a, w⟩, msg, state⟩ =>
        gmwProverStep generator (n + 7) (length (n + 7)) (f a) w msg state) := by
    unfold gmwProverStep
    refine IsPPTOn.cond (by fun_prop) ?_ (by fun_prop : ComputableInPolyTime _ _ _).isPPTOn
    exact (hsample.preprocess (ComputableInPolyTime.fst (encInstanceAuxInput enc) _)).map_with
      (by fun_prop)
  refine ⟨{
    State := GMW.TwoRoundState × Option GMW.ProverCoins
    stateEncoding := encProd GMW.encTwoRoundState (encSilentOption GMW.encProverCoins)
    init := fun _ _ _ => (.init, none)
    respond := fun n a w msg state =>
      gmwProverStep generator (n + 7) (length (n + 7)) (f a) w msg state
    invariant := fun _ state => state.1.round ≤ 2 ∧ state.1.challenge.length = 3
    growth := fun p _ => 20 + c_s * ((encInstanceAuxInput enc p).length + 1) ^ d_s
    polyTime_init := ComputableInPolyTime.const
      (GMW.TwoRoundState.init, (none : Option GMW.ProverCoins))
    isPPT_respond := hstep_ppt
    invariant_init := fun _ _ _ => ⟨Nat.zero_le _, rfl⟩
    polyBounded_growth := by growth_poly
    preserve := fun n a w msg state hinv res hres => ?_
    eval_interact := fun n a w prog => by
      rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
      simp only [eval_gmwProverStep]; rfl }⟩
  rcases state with ⟨st, _ | coins⟩
  · simp only [gmwProverStep, Option.isNone_none, ↓reduceIte] at hres
    supp_cases hres with ⟨coins, hcoins, rfl⟩
    have hstep := htwo_step (GMW.honestReply1 generator (length (n + 7)) (f a) coins)
      (GMW.honestReply2 (n + 7) (f a) coins) msg st hinv.1 hinv.2
    have hst' := htwo_len _ hstep.1 hstep.2
    have hc := hcoins_len (n, a, w) coins hcoins
    exact ⟨hstep, by enc_len at hc ⊢⟩
  · simp only [gmwProverStep, Option.isNone_some, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte] at hres
    supp_cases hres
    have hstep := htwo_step (GMW.honestReply1 generator (length (n + 7)) (f a) coins)
      (GMW.honestReply2 (n + 7) (f a) coins) msg st hinv.1 hinv.2
    have hst' := htwo_len _ hstep.1 hstep.2
    exact ⟨hstep, by enc_len⟩

end GMWRealization

/-- Single-session masked-3SAT `ZKProof` builder with uniform `GenerableZeroKnowledge` only (#6044;
see `GenerableZeroKnowledge`) and soundness `1 / 3` for any language `A` Karp-reducible via
`f : α → CNF ℕ` to `ThreeSAT`, from a pseudorandom generator with stretch at least `3 * k + 1`.
The bundled witness check `isWitness a w` is
`decide (w.length = (encCNF (f a)).length) && ThreeSAT.verifier (f a, w)` on the reduced formula
`f a`. -/
noncomputable def PseudorandomGenerator.singleZKProofOfReduction
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT) :
    ZKProof enc A (fun _ => 1 / 3) where
  verifier := GMW.gmwVerifier generator length f
  prover n a w := GMW.gmwProver generator (n + 7) (length (n + 7)) (f a) w
  isWitness a w := decide (w.length = (encCNF (f a)).length) && ThreeSAT.verifier (f a, w)
  polyTime_isWitness := by
    have := hf
    have henc := ComputableInPolyTime.encoding_comp (hf.comp (ComputableInPolyTime.fst enc encBits))
    fun_prop
  polyBalanced_isWitness := by
    obtain ⟨q, hq, hle⟩ := hf.polyBounded_length
    exact ⟨q, hq, fun ⟨a, w⟩ hw => by
      have hlen : w.length = (encCNF (f a)).length :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1
      exact hlen.le.trans (hle a)⟩
  mem_iff_exists_witness a := by
    rw [hred a, ThreeSAT.isVerifier (f a)]
    simp only [Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  isOraclePPT_verifier := GMW.isOraclePPTOn_gmwVerifier hG.polyTime hG.length_eq hf
  efficient_prover := efficientProver_gmwProver hG.polyTime hG.length_eq hf
  complete n a _ hw :=
    GMW.acceptProb_gmwVerifier_gmwProver hG.length_eq f n a ((Bool.and_eq_true _ _).mp hw).2
  sound n a ha P :=
    GMW.acceptProb_gmwVerifier_le hG.length_eq hstretch f n a (mt (hred a).mpr ha) P
  zero_knowledge Vstar hV :=
    ⟨GMW.gmwSimulator generator length f Vstar,
      GMW.isPPTOn_gmwSimulator hG.polyTime hG.length_eq hf hV,
      fun _ _ _ ha hw_comp hz hw_sat =>
        GMW.gmwView_indistinguishable_gmwSimulator hG hf hV ha hw_comp hz
          fun n => ((Bool.and_eq_true _ _).mp (hw_sat n)).2⟩

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library. Under `GMW.AdvicePRG enc generator length`, the
GMW proof system `hG.singleZKProofOfReduction hstretch hf hred` satisfies general auxiliary-input
zero-knowledge (`ZKProof.AuxiliaryInputZeroKnowledge`) across all arbitrary polynomially bounded
valid instance, witness, and auxiliary-input families. A nonuniform PRG satisfies the premise
(`NonuniformPRG.advicePRG`); the library's GMW theorem is
`NonuniformOneWay.exists_zkProof_of_mem_NP`. -/
theorem PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofOfReduction_of_advicePRG
    {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT)
    (hAdv : GMW.AdvicePRG enc generator length) :
    (hG.singleZKProofOfReduction hstretch hf hred).AuxiliaryInputZeroKnowledge := by
  intro Vstar hV
  exact ⟨GMW.gmwSimulator generator length f Vstar,
    GMW.isPPTOn_gmwSimulator hG.polyTime hG.length_eq hf hV,
    fun _ _ _ _ ha hw hz hz' hw_sat _ hadv =>
      hAdv.gmwView_negligible hf hV hadv ha hw hz hz'
        fun n => ((Bool.and_eq_true _ _).mp (hw_sat n)).2⟩

/-- Single-session masked-3SAT `ZKProof` builder for `ThreeSAT` with uniform
`GenerableZeroKnowledge` only (#6044; see `GenerableZeroKnowledge`) and soundness `1 / 3`, from any
pseudorandom generator with stretch at least `3 * k + 1`. -/
noncomputable def PseudorandomGenerator.singleZKProofThreeSAT
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k) :
    ZKProof encCNF ThreeSAT (fun _ => 1 / 3) :=
  hG.singleZKProofOfReduction hstretch (by fun_prop) (fun _ => Iff.rfl)

/-- A step toward the Goldreich–Micali–Wigderson theorem, not that theorem: it rests on
`GMW.AdvicePRG`, a premise novel to this library. Under `GMW.AdvicePRG encCNF generator length`,
the GMW proof system `hG.singleZKProofThreeSAT hstretch` satisfies general auxiliary-input
zero-knowledge (`ZKProof.AuxiliaryInputZeroKnowledge`). The library's GMW theorem is
`NonuniformOneWay.exists_zkProof_of_mem_NP`. -/
theorem PseudorandomGenerator.auxiliaryInputZeroKnowledge_singleZKProofThreeSAT_of_advicePRG
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k)
    (hAdv : GMW.AdvicePRG encCNF generator length) :
    (hG.singleZKProofThreeSAT hstretch).AuxiliaryInputZeroKnowledge :=
  hG.auxiliaryInputZeroKnowledge_singleZKProofOfReduction_of_advicePRG hstretch (by fun_prop)
    (fun _ => Iff.rfl) hAdv

end Cslib.Crypto
