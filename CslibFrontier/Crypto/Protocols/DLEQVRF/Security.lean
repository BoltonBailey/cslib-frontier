/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Certified DDH Pseudorandomness for Word-Level DLEQ-VRF (Single-Challenge Non-Adaptive ROM)

This module formalizes a word-level Chaum–Pedersen DLEQ-VRF over an arbitrary
`PrimeOrderGroupFamily` with a lazy word random oracle `dleqWordRO`, together with uniform strict
(oracle-)PPT certificates for its algorithms (`dleqVRFKeyGen`, `dleqVRFEval`, `dleqVRFVerify`,
`dleqVRFSimProof`) and an explicit certified DDH reduction `dleqVRFToDDH` (`isPPT_dleqVRFToDDH`).

**Scope (original formalization over `PrimeOrderGroupFamily`, not full adaptive VRF
pseudorandomness).** `dleqVRFRealWordGame` and `dleqVRFRandomWordGame` model **single-challenge,
random-input, non-adaptive programmable-ROM pseudorandomness**:

* There is no VRF evaluation oracle on other inputs: the adversary receives only the single
  challenge `(d, pk, u, γ, proof)` where `u = b • g` is a random group element drawn via
  `F.sampleExp n d`.
* There are no pre-challenge random-oracle queries: the distinguisher `A : OracleDistinguisher`
  executes after the honest proof (`dleqVRFRealWordGame`) or simulated proof
  (`dleqVRFRandomWordGame`) has populated the initially empty lazy random-oracle cache.
* Input-to-group hashing (`x ↦ H(x) ∈ G`) is not modeled; the challenge input is already the
  encoded group element `F.encode d u`.
* Soundness against wrong-output forgeries requires `chalLen n` large (see the fixed-group ROM
  soundness bounds in `CslibFrontier.Crypto.Protocols.DLEQVRF`); single-challenge non-adaptive
  pseudorandomness holds for every unary-polytime `chalLen` because the real proof is generated
  against an initially empty oracle cache, so programming never collides with an earlier query.

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFKeyPair`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFProof`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFEvalOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQHashQuery`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFChallenge` and their generated encodings: word-level
  key pairs, Chaum–Pedersen proofs, evaluation outputs, domain-separated random-oracle queries, and
  adversary challenge inputs.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqWordRO`: lazy word random oracle memoizing independent
  `BitString.sampleList m` draws across arbitrary `List Bool` queries.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFKeyGen`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFEval`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFSimProof`: fair-coin word-level key generation, ROM
  evaluation/proving, ROM verification, and witness-free proof simulation.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRealWordGame`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRandomWordGame`: single-challenge, random-input,
  non-adaptive programmable-ROM real and ideal-random pseudorandomness games.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFToDDH`: explicit `PrimeOrderGroupFamily.DDHDistinguisher`
  simulating the Chaum–Pedersen Fiat–Shamir proof and lazy random oracle without `sk`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_of_eval`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_of_simProof`: honest proofs and programmed
  simulated proofs verify with probability `1` against `dleqWordRO`.
* `Cslib.Crypto.Protocols.DLEQVRF.isPPTOn_dleqVRFKeyGen`,
  `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPTOn_dleqVRFEval`,
  `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPTOn_dleqVRFVerify`,
  `Cslib.Crypto.Protocols.DLEQVRF.isPPTOn_dleqVRFSimProof`: uniform strict-(oracle-)PPT
  certificates for the scheme algorithms and proof simulator.
* `Cslib.Crypto.Protocols.DLEQVRF.isPPT_dleqVRFToDDH`: uniform strict-PPT certificate for
  `dleqVRFToDDH` from `ComputableInPolyTime chalLen encUnary encUnary` and
  `IsOraclePPT encBool A`.
* `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFRealWordGame_randomWordGame_le`: concrete
  advantage bound `≤ ddhAdvantage + 7 / 2 ^ n` for every `OracleDistinguisher`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFWord_singleChallenge_pseudorandom_of_ddh`: asymptotic
  single-challenge, random-input, non-adaptive programmable-ROM pseudorandomness under
  `PrimeOrderGroupFamily.DDH`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 and Definition 10.8, pp. 410–411)
  for the `PrimeOrderGroupFamily.DDH` assumption, and Section 19.5.2 (Figure 19.7 and Theorem
  19.10, pp. 777–778) for the Chaum–Pedersen protocol.
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Domain records and encodings -/

/-- A word-level DLEQ-VRF key pair: the secret exponent `secretKey < F.order d` (stored as a
natural number in binary) and the encoded public key word `F.smul (d, secretKey, encode g)`. -/
structure DLEQVRFKeyPair where
  /-- Secret exponent `sk`. -/
  secretKey : ℕ
  /-- Encoded public key `sk • g`. -/
  publicKey : List Bool
  deriving DecidableEq

/-- Encoding of `DLEQVRFKeyPair`: framed binary `secretKey` followed by `publicKey`. -/
enc_structure encDLEQVRFKeyPair : DLEQVRFKeyPair where
  secretKey : encNat, publicKey : encBits

/-- A word-level Chaum–Pedersen DLEQ proof `(t₁, t₂, z)`: encoded commitments `commitBase = r • g`
and `commitInput = r • u`, and the canonical scalar response `response < F.order d`. -/
structure DLEQVRFProof where
  /-- Encoded base commitment `r • g`. -/
  commitBase : List Bool
  /-- Encoded input commitment `r • u`. -/
  commitInput : List Bool
  /-- Scalar response `z = (r + c * sk) mod q`. -/
  response : ℕ
  deriving DecidableEq

/-- Encoding of `DLEQVRFProof`: framed `commitBase`, framed `commitInput`, then binary
`response`. -/
enc_structure encDLEQVRFProof : DLEQVRFProof where
  commitBase : encBits, commitInput : encBits, response : encNat

/-- Output of word-level DLEQ-VRF evaluation: the encoded pre-output `output = sk • u` together
with its Chaum–Pedersen proof `proof`. -/
structure DLEQVRFEvalOutput where
  /-- Encoded pre-output `γ = sk • u`. -/
  output : List Bool
  /-- Non-interactive Chaum–Pedersen DLEQ proof. -/
  proof : DLEQVRFProof
  deriving DecidableEq

/-- Encoding of `DLEQVRFEvalOutput`: framed `output` followed by `encDLEQVRFProof proof`. -/
enc_structure encDLEQVRFEvalOutput : DLEQVRFEvalOutput where
  output : encBits, proof : encDLEQVRFProof

/-- Domain-separated Chaum–Pedersen Fiat–Shamir random-oracle query bundling the public group
parameters `d`, statement `(input, publicKey, output)`, and commitments
`(commitBase, commitInput)`. -/
structure DLEQHashQuery (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded VRF input element `u`. -/
  input : List Bool
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Encoded VRF pre-output `γ`. -/
  output : List Bool
  /-- Encoded base commitment `t₁`. -/
  commitBase : List Bool
  /-- Encoded input commitment `t₂`. -/
  commitInput : List Bool

/-- Encoding of `DLEQHashQuery F`: framed tuple of `groupParameters`, `input`, `publicKey`,
`output`, `commitBase`, and `commitInput`. -/
enc_structure encDLEQHashQuery (F : PrimeOrderGroupFamily) : DLEQHashQuery F where
  groupParameters : F.encDesc, input : encBits, publicKey : encBits,
  output : encBits, commitBase : encBits, commitInput : encBits

/-- Challenge input given to a word-level DLEQ-VRF pseudorandomness distinguisher: group parameters
`d`, encoded public key `pk`, encoded input `u`, encoded challenge output `γ`, and proof `proof`. -/
structure DLEQVRFChallenge (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Encoded challenge input `u`. -/
  input : List Bool
  /-- Encoded challenge output `γ` (`sk • u` in real, independent `rγ • g` in random). -/
  output : List Bool
  /-- Chaum–Pedersen proof (honest in real, simulated in random). -/
  proof : DLEQVRFProof

/-- Encoding of `DLEQVRFChallenge F`: framed tuple of `groupParameters`, `publicKey`, `input`,
`output`, and `encDLEQVRFProof proof`. -/
enc_structure encDLEQVRFChallenge (F : PrimeOrderGroupFamily) : DLEQVRFChallenge F where
  groupParameters : F.encDesc, publicKey : encBits, input : encBits,
  output : encBits, proof : encDLEQVRFProof

/-! ### Lazy word random oracle and word-level DLEQ-VRF algorithms -/

/-- Lazy word random oracle answering every `List Bool` query with a memoized uniform `m`-bit
string sampled by `BitString.sampleList m`. -/
@[expose] noncomputable def dleqWordRO (m : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  Cslib.memoize (fun _ => BitString.sampleList m) req.2

/-- Fair-coin word-level key generation for the DLEQ-VRF over `F`: sample `sk ← F.sampleExp n d`
(within statistical distance `1 / 2 ^ n` of uniform on `ZMod (F.order d)`) and compute the encoded
public key `F.smul (d, sk, F.encode d (F.generator d))`. -/
@[expose] noncomputable def dleqVRFKeyGen (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp DLEQVRFKeyPair := do
  let sk ← F.sampleExp n d
  return { secretKey := sk, publicKey := F.smul (d, sk, F.encode d (F.generator d)) }

/-- Fair-coin word-level ROM evaluation and Chaum–Pedersen proving for the DLEQ-VRF over `F`:
compute `pk = sk • g` and `output = sk • input`, sample commitment nonce `r ← F.sampleExp n d`,
query the word random oracle at `encDLEQHashQuery` reading `chalLen n` bits, and return `output`
with `response = (r + ofBits cWord * sk) % F.order d`. -/
@[expose] noncomputable def dleqVRFEval (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (sk : ℕ) (input : List Bool) : FunctionOracleComp Unit DLEQVRFEvalOutput := do
  let q := F.order d
  let pk := F.smul (d, sk, F.encode d (F.generator d))
  let output := F.smul (d, sk, input)
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let commitBase := F.smul (d, r, F.encode d (F.generator d))
  let commitInput := F.smul (d, r, input)
  let query := encDLEQHashQuery F
    { groupParameters := d, input, publicKey := pk, output, commitBase, commitInput }
  let cWord ← List.take (chalLen n) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), query)
  let response := (r + ofBits cWord * sk) % q
  return { output, proof := { commitBase, commitInput, response } }

/-- Word-level ROM verification for the DLEQ-VRF over `F`: query the random oracle at
`encDLEQHashQuery` reading `chalLen n` bits and check canonical range `proof.response < F.order d`
together with the two Chaum–Pedersen equations `z • g = t₁ + c • pk` and `z • u = t₂ + c • γ`. -/
@[expose] def dleqVRFVerify (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (pk input output : List Bool) (proof : DLEQVRFProof) : FunctionOracleComp Unit Bool := do
  let q := F.order d
  let query := encDLEQHashQuery F
    { groupParameters := d, input, publicKey := pk, output,
      commitBase := proof.commitBase, commitInput := proof.commitInput }
  let cWord ← List.take (chalLen n) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), query)
  let c := ofBits cWord
  let lhsBase := F.smul (d, proof.response, F.encode d (F.generator d))
  let rhsBase := F.add (d, proof.commitBase, F.smul (d, c, pk))
  let lhsInput := F.smul (d, proof.response, input)
  let rhsInput := F.add (d, proof.commitInput, F.smul (d, c, output))
  return decide (proof.response < q) && decide (lhsBase = rhsBase) && decide (lhsInput = rhsInput)

/-- Fair-coin witness-free Chaum–Pedersen proof simulator on words: sample `z ← F.sampleExp n d`
and compute `commitBase = z • g - c • pk` and `commitInput = z • input - c • output` using
`negC = F.order d - ofBits cWord % F.order d`. -/
@[expose] noncomputable def dleqVRFSimProof (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk input output cWord : List Bool) : ProbComp DLEQVRFProof := do
  let q := F.order d
  let z ← F.sampleExp n d
  let negC := q - ofBits cWord % q
  let commitBase := F.add (d, F.smul (d, z, F.encode d (F.generator d)), F.smul (d, negC, pk))
  let commitInput := F.add (d, F.smul (d, z, input), F.smul (d, negC, output))
  return { commitBase, commitInput, response := z }

/-! ### Completeness of honest and simulated proofs -/

private theorem add_smul_sub_mod {F : PrimeOrderGroupFamily} (d : F.Desc) (z c : ℕ)
    (x y : F.Carrier d) :
    F.add (d, F.smul (d, z, F.encode d x), F.smul (d, F.order d - c % F.order d, F.encode d y)) =
      F.encode d ((z : ZMod (F.order d)) • x - (c : ZMod (F.order d)) • y) := by
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul,
    sub_eq_add_neg]

private theorem run_dleqWordRO (m : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    (dleqWordRO m ((), q)).run cache = Cslib.memoize (fun _ => BitString.sampleList m) q cache :=
  rfl

private theorem runState_dleqVRFVerify_of_lookup (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pk input output : List Bool) (proof : DLEQVRFProof)
    (cache : List (List Bool × List Bool)) (w : List Bool)
    (hlook : cache.lookup (encDLEQHashQuery F
      { groupParameters := d, input, publicKey := pk, output,
        commitBase := proof.commitBase, commitInput := proof.commitInput }) = some w) :
    ((dleqVRFVerify F chalLen n d pk input output proof).runState
        (dleqWordRO (chalLen n))).run cache =
      pure (decide (proof.response < F.order d) &&
          decide (F.smul (d, proof.response, F.encode d (F.generator d)) =
            F.add (d, proof.commitBase, F.smul (d, ofBits (List.take (chalLen n) w), pk))) &&
          decide (F.smul (d, proof.response, input) =
            F.add (d, proof.commitInput, F.smul (d, ofBits (List.take (chalLen n) w), output))),
        cache) := by
  simp only [dleqVRFVerify, ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_map,
    StateT.run_pure, run_dleqWordRO, Cslib.memoize_of_some _ _ _ _ hlook, map_pure, pure_bind]

private theorem eval_verify_honest_eq_true (F : PrimeOrderGroupFamily) (d : F.Desc)
    (sk r c : ℕ) (u : F.Carrier d) :
    let q := F.order d
    let pk := F.encode d ((sk : ZMod q) • F.generator d)
    let input := F.encode d u
    let output := F.encode d ((sk : ZMod q) • u)
    let commitBase := F.encode d ((r : ZMod q) • F.generator d)
    let commitInput := F.encode d ((r : ZMod q) • u)
    let response := (r + c * sk) % q
    (decide (response < q) &&
        decide (F.smul (d, response, F.encode d (F.generator d)) =
          F.add (d, commitBase, F.smul (d, c, pk))) &&
        decide (F.smul (d, response, input) =
          F.add (d, commitInput, F.smul (d, c, output)))) = true := by
  have hlt : (r + c * sk) % F.order d < F.order d := Nat.mod_lt _ (F.prime_order d).pos
  have hbase : F.smul (d, (r + c * sk) % F.order d, F.encode d (F.generator d)) =
      F.add (d, F.encode d ((r : ZMod (F.order d)) • F.generator d),
        F.smul (d, c, F.encode d ((sk : ZMod (F.order d)) • F.generator d))) := by
    simp only [F.smul_encode, F.add_encode, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      add_smul, mul_smul]
  have hinput : F.smul (d, (r + c * sk) % F.order d, F.encode d u) =
      F.add (d, F.encode d ((r : ZMod (F.order d)) • u),
        F.smul (d, c, F.encode d ((sk : ZMod (F.order d)) • u))) := by
    simp only [F.smul_encode, F.add_encode, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      add_smul, mul_smul]
  simp only [hlt, hbase, hinput, decide_true, Bool.and_self]

/-- **Completeness of the word-level Chaum–Pedersen DLEQ-VRF**: for any secret exponent `sk`,
group input `u`, and initial random-oracle cache `cache`, running `dleqVRFEval` on `F.encode d u`
and immediately running `dleqVRFVerify` against `dleqWordRO (chalLen n)` accepts with probability
`1`. -/
theorem dleqVRFVerify_of_eval (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (sk : ℕ) (u : F.Carrier d) (cache : List (List Bool × List Bool)) :
    ProbComp.eval (do
      let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
      let input := F.encode d u
      let (evalOut, cache') ←
        ((dleqVRFEval F chalLen n d sk input).runState (dleqWordRO (chalLen n))).run cache
      let (ok, _) ←
        ((dleqVRFVerify F chalLen n d pk input evalOut.output evalOut.proof).runState
          (dleqWordRO (chalLen n))).run cache'
      return ok) = PMF.pure true := by
  simp only [dleqVRFEval, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_pure, F.smul_encode, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
    (PMF.bind_const _ _)
  have hstep : ∀ (w : List Bool) (cache' : List (List Bool × List Bool)),
      cache'.lookup (encDLEQHashQuery F
        { groupParameters := d, input := F.encode d u,
          publicKey := F.encode d ((sk : ZMod (F.order d)) • F.generator d),
          output := F.encode d ((sk : ZMod (F.order d)) • u),
          commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d),
          commitInput := F.encode d ((r : ZMod (F.order d)) • u) }) = some w →
      ((dleqVRFVerify F chalLen n d
          (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
          (F.encode d u) (F.encode d ((sk : ZMod (F.order d)) • u))
          { commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d),
            commitInput := F.encode d ((r : ZMod (F.order d)) • u),
            response := (r + ofBits (List.take (chalLen n) w) * sk) % F.order d }).runState
          (dleqWordRO (chalLen n))).run cache' =
        pure (true, cache') := by
    intro w cache' hlk
    have h1 := runState_dleqVRFVerify_of_lookup F chalLen n d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      (F.encode d u) (F.encode d ((sk : ZMod (F.order d)) • u))
      { commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d),
        commitInput := F.encode d ((r : ZMod (F.order d)) • u),
        response := (r + ofBits (List.take (chalLen n) w) * sk) % F.order d }
      cache' w hlk
    rw [h1, eval_verify_honest_eq_true]
  cases hlook : cache.lookup (encDLEQHashQuery F
    { groupParameters := d, input := F.encode d u,
      publicKey := F.encode d ((sk : ZMod (F.order d)) • F.generator d),
      output := F.encode d ((sk : ZMod (F.order d)) • u),
      commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d),
      commitInput := F.encode d ((r : ZMod (F.order d)) • u) }) with
  | some w =>
    rw [run_dleqWordRO, Cslib.memoize_of_some _ _ _ _ hlook, ProbComp.eval_pure,
      PMF.pure_bind, hstep w cache hlook]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
  | none =>
    rw [run_dleqWordRO, Cslib.memoize_of_none _ _ _ hlook, ProbComp.eval_bind,
      PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w _ => ?_).trans
      (PMF.bind_const _ _)
    rw [ProbComp.eval_pure, PMF.pure_bind, hstep w _ (by simp [List.lookup])]
    simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Every simulated proof produced by `dleqVRFSimProof` on encoded group elements `(pk, u, γ)` and
challenge word `cWord` of length at most `chalLen n` verifies with probability `1` when the lazy
random oracle cache is programmed at its query with `cWord`. -/
theorem dleqVRFVerify_of_simProof (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (pk u γ : F.Carrier d) (cWord : List Bool) (hc : cWord.length ≤ chalLen n)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (do
      let pkWord := F.encode d pk
      let inputWord := F.encode d u
      let outputWord := F.encode d γ
      let proof ← dleqVRFSimProof F n d pkWord inputWord outputWord cWord
      let query := encDLEQHashQuery F
        { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
          commitBase := proof.commitBase, commitInput := proof.commitInput }
      let (ok, _) ←
        ((dleqVRFVerify F chalLen n d pkWord inputWord outputWord proof).runState
          (dleqWordRO (chalLen n))).run ((query, cWord) :: cache)
      return ok) = PMF.pure true := by
  simp only [dleqVRFSimProof, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun z hz => ?_).trans
    (PMF.bind_const _ _)
  have hzlt : z < F.order d := F.lt_order_of_mem_support_sampleExp hz
  have hcons : ∀ q, ((q, cWord) :: cache).lookup q = some cWord := fun q => by simp [List.lookup]
  rw [runState_dleqVRFVerify_of_lookup _ _ _ _ _ _ _ _ _ _ (hcons _), add_smul_sub_mod,
    add_smul_sub_mod]
  simp only [List.take_of_length_le hc, F.smul_encode, F.add_encode, sub_add_cancel, hzlt,
    decide_true, Bool.and_self, ProbComp.eval_pure, PMF.pure_bind]

/-! ### Uniform strict-(oracle-)PPT certificates for the scheme algorithms -/

/-- `dleqVRFKeyGen` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate]
theorem isPPTOn_dleqVRFKeyGen {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encDLEQVRFKeyPair (fun a => dleqVRFKeyGen F (n a) (d a)) := by
  realize_ppt [dleqVRFKeyGen]

/-- `dleqVRFEval` is uniform strict oracle-PPT whenever `chalLen`, `n`, `d`, `sk`, and `input`
are computable in polynomial time. -/
theorem isOraclePPTOn_dleqVRFEval {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {chalLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc} {sk : γ → ℕ} {input : γ → List Bool}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hinput : ComputableInPolyTime input encIn encBits) :
    IsOraclePPTOn encIn encDLEQVRFEvalOutput
      (fun a => dleqVRFEval F chalLen (n a) (d a) (sk a) (input a)) := by
  realize_ppt [dleqVRFEval]

/-- `dleqVRFVerify` is uniform strict oracle-PPT whenever `chalLen`, `n`, `d`, `pk`, `input`,
`output`, and `proof` are computable in polynomial time. -/
theorem isOraclePPTOn_dleqVRFVerify {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {chalLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc}
    {pk input output : γ → List Bool} {proof : γ → DLEQVRFProof}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hproof : ComputableInPolyTime proof encIn encDLEQVRFProof) :
    IsOraclePPTOn encIn encBool
      (fun a => dleqVRFVerify F chalLen (n a) (d a) (pk a) (input a) (output a) (proof a)) := by
  realize_ppt [dleqVRFVerify]

/-- `dleqVRFSimProof` is uniform strict PPT whenever `n`, `d`, `pk`, `input`, `output`, and
`cWord` are computable in polynomial time. -/
@[program_certificate]
theorem isPPTOn_dleqVRFSimProof {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {pk input output cWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hcWord : ComputableInPolyTime cWord encIn encBits) :
    IsPPTOn encIn encDLEQVRFProof
      (fun a => dleqVRFSimProof F (n a) (d a) (pk a) (input a) (output a) (cWord a)) := by
  realize_ppt [dleqVRFSimProof]

/-! ### Single-challenge, random-input, non-adaptive ROM games and certified DDH reduction -/

/-- Single-challenge, random-input, non-adaptive programmable-ROM real game for the word-level
DLEQ-VRF: draw `d ← setup n`, generate `(sk, pk)` via `dleqVRFKeyGen`, sample a random group input
`u = inputExp • g` via `F.sampleExp n d`, run `dleqVRFEval` against `dleqWordRO (chalLen n)` from
the empty cache, and run `A` on `encDLEQVRFChallenge` with the resulting lazy random-oracle
cache. -/
@[expose] noncomputable def dleqVRFRealWordGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let (evalOut, cache) ←
      ((dleqVRFEval F chalLen n d keyPair.secretKey input).runState
        (dleqWordRO (chalLen n))).run []
    let challenge : DLEQVRFChallenge F :=
      { groupParameters := d, publicKey := keyPair.publicKey, input,
        output := evalOut.output, proof := evalOut.proof }
    let (guess, _) ←
      ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run cache
    return guess

/-- Single-challenge, random-input, non-adaptive programmable-ROM ideal-random game for the
word-level DLEQ-VRF: draw `d ← setup n`, generate `(sk, pk)` via `dleqVRFKeyGen`, sample
independent random group elements `u = inputExp • g` and `γ = outputExp • g` via `F.sampleExp n d`,
draw a uniform challenge word `cWord ← BitString.sampleList (chalLen n)`, simulate a proof via
`dleqVRFSimProof`, program the lazy random oracle at the challenge query with `cWord`, and run `A`
on `encDLEQVRFChallenge`. -/
@[expose] noncomputable def dleqVRFRandomWordGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleExp n d
    let outputExp ← F.sampleExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let output := F.encode d ((outputExp : ZMod (F.order d)) • F.generator d)
    let cWord ← BitString.sampleList (chalLen n)
    let proof ← dleqVRFSimProof F n d keyPair.publicKey input output cWord
    let query := encDLEQHashQuery F
      { groupParameters := d, input, publicKey := keyPair.publicKey, output,
        commitBase := proof.commitBase, commitInput := proof.commitInput }
    let challenge : DLEQVRFChallenge F :=
      { groupParameters := d, publicKey := keyPair.publicKey, input, output, proof }
    let (guess, _) ←
      ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
        [(query, cWord)]
    return guess

/-- Explicit `PrimeOrderGroupFamily.DDHDistinguisher` reducing single-challenge, random-input,
non-adaptive programmable-ROM DLEQ-VRF pseudorandomness to `F.DDH`: given `(d, pk, u, γ)`, sample
`cWord ← BitString.sampleList (chalLen n)` and a witness-free simulated proof via
`dleqVRFSimProof`, program the lazy word random oracle `dleqWordRO (chalLen n)` at the challenge
query with `cWord`, and run `A n (encDLEQVRFChallenge ...)`. Certified uniform strict PPT by
`isPPT_dleqVRFToDDH`. -/
noncomputable def dleqVRFToDDH (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) : F.DDHDistinguisher := fun n d pk u γ => do
  let pkWord := F.encode d pk
  let inputWord := F.encode d u
  let outputWord := F.encode d γ
  let cWord ← BitString.sampleList (chalLen n)
  let proof ← dleqVRFSimProof F n d pkWord inputWord outputWord cWord
  let query := encDLEQHashQuery F
    { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
      commitBase := proof.commitBase, commitInput := proof.commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := d, publicKey := pkWord, input := inputWord, output := outputWord, proof }
  let (guess, _) ←
    ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
      [(query, cWord)]
  return guess

private structure DLEQRunInput where
  secParam : ℕ
  challengeWord : List Bool
  programmedQuery : List Bool
  programmedReply : List Bool

private enc_structure encDLEQRunInput : DLEQRunInput where
  secParam : encUnary, challengeWord : encBits,
  programmedQuery : encBits, programmedReply : encBits

private theorem isPPTOn_run_dleqWordRO {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsPPTOn encDLEQRunInput (encProd encBool (encMemoCache encBits encBits)) fun x =>
      ((A x.secParam x.challengeWord).runState (dleqWordRO (chalLen x.secParam))).run
        [(x.programmedQuery, x.programmedReply)] := by
  have hsample : IsPPTOn encDLEQRunInput encBits
      fun x => BitString.sampleList (chalLen x.secParam) :=
    (hchal.comp (by fun_prop : ComputableInPolyTime DLEQRunInput.secParam
      encDLEQRunInput encUnary)).sampleList
  obtain ⟨cS, dS, hlenS⟩ := hsample.length_le
  refine hA.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (prepare := fun x : DLEQRunInput => (x.secParam, x.challengeWord))
    (initial := fun x : DLEQRunInput => [(x.programmedQuery, x.programmedReply)])
    (entryBound := fun x query => 2 * query.length + cS * ((encDLEQRunInput x).length + 1) ^ dS + 1)
    (by fun_prop) ?_ (by fun_prop) (by growth_poly) ?_
  · exact IsPPTOn.memoize
      (compute := fun (p : DLEQRunInput × (Unit × List Bool) × List (List Bool × List Bool)) _ =>
        BitString.sampleList (chalLen p.1.secParam))
      (hsample.preprocess (prepare := Prod.fst) (by fun_prop))
      (by fun_prop) (by fun_prop)
  · intro x req cache result hresult
    rw [dleqWordRO, ProbComp.eval_memoize] at hresult
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with
      ⟨_, heq⟩ | ⟨_, hval, heq⟩
    · exact Or.inl heq
    · have hlen := hlenS x result.1 hval
      exact Or.inr ⟨(req.2, result.1), heq, by enc_len at hlen ⊢⟩

private structure DLEQChalStage (F : PrimeOrderGroupFamily) where
  ddh : F.DDHInput
  cWord : List Bool

private enc_structure encDLEQChalStage (F : PrimeOrderGroupFamily) : DLEQChalStage F where
  ddh : F.encDDHInput, cWord : encBits

private def mkRunInput (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (cWord : List Bool) (proof : DLEQVRFProof) : DLEQRunInput :=
  let pkWord := F.encode x.groupParameters x.leftPublic
  let inputWord := F.encode x.groupParameters x.rightPublic
  let outputWord := F.encode x.groupParameters x.candidateShared
  let query := encDLEQHashQuery F
    { groupParameters := x.groupParameters, input := inputWord, publicKey := pkWord,
      output := outputWord, commitBase := proof.commitBase, commitInput := proof.commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := x.groupParameters, publicKey := pkWord, input := inputWord,
      output := outputWord, proof }
  { secParam := x.secParam, challengeWord := encDLEQVRFChallenge F challenge,
    programmedQuery := query, programmedReply := cWord }

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

private theorem computableInPolyTime_mkRunInput (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : DLEQChalStage F × DLEQVRFProof => mkRunInput F p.1.ddh p.1.cWord p.2)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encDLEQRunInput := by
  have hquery : ComputableInPolyTime (fun p : DLEQChalStage F × DLEQVRFProof =>
      encDLEQHashQuery F ⟨p.1.ddh.groupParameters,
        F.encode p.1.ddh.groupParameters p.1.ddh.rightPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.leftPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.candidateShared,
        p.2.commitBase, p.2.commitInput⟩)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encBits :=
    (by fun_prop : ComputableInPolyTime _ _ (encDLEQHashQuery F)).encoding_comp
  have hchall : ComputableInPolyTime (fun p : DLEQChalStage F × DLEQVRFProof =>
      encDLEQVRFChallenge F ⟨p.1.ddh.groupParameters,
        F.encode p.1.ddh.groupParameters p.1.ddh.leftPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.rightPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.candidateShared, p.2⟩)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encBits :=
    (by fun_prop : ComputableInPolyTime _ _ (encDLEQVRFChallenge F)).encoding_comp
  exact encDLEQRunInput_mk_polyTime (by fun_prop) hchall hquery (by fun_prop)

private noncomputable def runDLEQWordRO (chalLen : ℕ → ℕ) (A : OracleDistinguisher)
    (r : DLEQRunInput) : ProbComp Bool :=
  Prod.fst <$>
    ((A r.secParam r.challengeWord).runState (dleqWordRO (chalLen r.secParam))).run
      [(r.programmedQuery, r.programmedReply)]

private theorem isPPTOn_simAndRun {F : PrimeOrderGroupFamily} {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsPPTOn (encDLEQChalStage F) encBool (fun s => do
      let r ← (fun proof => mkRunInput F s.ddh s.cWord proof) <$>
        dleqVRFSimProof F s.ddh.secParam s.ddh.groupParameters
          (F.encode s.ddh.groupParameters s.ddh.leftPublic)
          (F.encode s.ddh.groupParameters s.ddh.rightPublic)
          (F.encode s.ddh.groupParameters s.ddh.candidateShared) s.cWord
      runDLEQWordRO chalLen A r) := by
  have hsim : IsPPTOn (encDLEQChalStage F) encDLEQVRFProof
      fun s => dleqVRFSimProof F s.ddh.secParam s.ddh.groupParameters
        (F.encode s.ddh.groupParameters s.ddh.leftPublic)
        (F.encode s.ddh.groupParameters s.ddh.rightPublic)
        (F.encode s.ddh.groupParameters s.ddh.candidateShared) s.cWord := by
    realize_ppt
  exact (hsim.map_with (computableInPolyTime_mkRunInput F)).bind
    ((isPPTOn_run_dleqWordRO hchal hA).map (by fun_prop))

/-- `dleqVRFToDDH` is uniform strict PPT whenever `chalLen` is unary-polytime and `A` is uniform
strict oracle-PPT. -/
theorem isPPT_dleqVRFToDDH {F : PrimeOrderGroupFamily} {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    (dleqVRFToDDH F chalLen A).IsPPT := by
  have hchalStep : IsPPTOn F.encDDHInput (encDLEQChalStage F)
      fun x => (DLEQChalStage.mk x) <$> BitString.sampleList (chalLen x.secParam) := by
    realize_ppt
  refine (hchalStep.bind (isPPTOn_simAndRun hchal hA)).congr fun x => ?_
  simp only [dleqVRFToDDH, runDLEQWordRO, mkRunInput, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-! ### Concrete and asymptotic DDH pseudorandomness bounds -/

private noncomputable def simContinuation (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d)
    (cWord : List Bool) (z : ZMod (F.order d)) : Game :=
  let c : ZMod (F.order d) := ofBits cWord
  let pkWord := F.encode d pk
  let inputWord := F.encode d u
  let outputWord := F.encode d γ
  let commitBase := F.encode d (z • F.generator d - c • pk)
  let commitInput := F.encode d (z • u - c • γ)
  let query := encDLEQHashQuery F
    { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
      commitBase, commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := d, publicKey := pkWord, input := inputWord, output := outputWord,
      proof := { commitBase, commitInput, response := z.val } }
  (ProbComp.eval
    (((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
      [(query, cWord)])).map Prod.fst

private theorem eval_dleqVRFToDDH_eq (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    ProbComp.eval (dleqVRFToDDH F chalLen A n d pk u γ) =
      (BitString.uniformList (chalLen n)).bind fun cWord =>
        (ProbComp.eval (F.sampleExp n d)).bind fun z =>
          simContinuation F chalLen A n d pk u γ cWord (z : ZMod (F.order d)) := by
  simp only [dleqVRFToDDH, dleqVRFSimProof, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun cWord =>
    PMF.bind_congr_on_support _ _ _ fun z hz => ?_)
  have hzlt : z < F.order d := F.lt_order_of_mem_support_sampleExp hz
  simp only [simContinuation, add_smul_sub_mod, ZMod.val_natCast_of_lt hzlt, PMF.map,
    Function.comp_def]

private theorem advantage_dleqVRFToDDH_ideal_le (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    Game.advantage (ProbComp.eval (dleqVRFToDDH F chalLen A n d pk u γ))
      ((BitString.uniformList (chalLen n)).bind fun cWord =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
          simContinuation F chalLen A n d pk u γ cWord z) ≤ 1 / 2 ^ n := by
  rw [eval_dleqVRFToDDH_eq]
  exact Game.advantage_bind_le_nnreal _ _ _ fun cWord =>
    F.advantage_bind_sampleExp_le n d (simContinuation F chalLen A n d pk u γ cWord)

private theorem realWordGameAt_eq (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (do
      let keyPair ← dleqVRFKeyGen F n d
      let inputExp ← F.sampleExp n d
      let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
      let (evalOut, cache) ←
        ((dleqVRFEval F chalLen n d keyPair.secretKey input).runState
          (dleqWordRO (chalLen n))).run []
      let challenge : DLEQVRFChallenge F :=
        { groupParameters := d, publicKey := keyPair.publicKey, input,
          output := evalOut.output, proof := evalOut.proof }
      let (guess, _) ←
        ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run cache
      return guess) =
      (ProbComp.eval (F.sampleExp n d)).bind fun sk =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          (ProbComp.eval (F.sampleExp n d)).bind fun r =>
            (BitString.uniformList (chalLen n)).bind fun cWord =>
              simContinuation F chalLen A n d
                ((sk : ZMod (F.order d)) • F.generator d)
                ((b : ZMod (F.order d)) • F.generator d)
                (((sk : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d)
                cWord ((r : ZMod (F.order d)) + (ofBits cWord : ZMod (F.order d)) * sk) := by
  simp only [dleqVRFKeyGen, dleqVRFEval, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_map,
    StateT.run_pure, run_dleqWordRO, Cslib.memoize_of_none _ _ [] rfl, F.smul_encode,
    BitString.eval_sampleList, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun b =>
      congrArg (PMF.bind _) (funext fun r =>
        PMF.bind_congr_on_support _ _ _ fun cWord hcWord => ?_)))
  have hval : ((r : ZMod (F.order d)) + (ofBits cWord : ZMod (F.order d)) * sk).val =
      (r + ofBits cWord * sk) % F.order d := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
  have hcancel (x : F.Carrier d) :
      ((r : ZMod (F.order d)) + (ofBits cWord : ZMod (F.order d)) * sk) • x -
        (ofBits cWord : ZMod (F.order d)) • ((sk : ZMod (F.order d)) • x) =
      (r : ZMod (F.order d)) • x := by
    rw [add_smul, mul_smul, add_sub_cancel_right]
  simp only [simContinuation,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hcWord).le,
    hval, mul_smul, hcancel, PMF.map, Function.comp_def]

private theorem advantage_dleqVRFRealWordGame_ddhRealGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
      (F.ddhRealGame setup (dleqVRFToDDH F chalLen A) n) ≤ 4 / 2 ^ n := by
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [realWordGameAt_eq]
  let k (sk b r : ZMod (F.order d)) : Game :=
    (BitString.uniformList (chalLen n)).bind fun cWord =>
      simContinuation F chalLen A n d (sk • F.generator d) (b • F.generator d)
        ((sk * b) • F.generator d) cWord (r + (ofBits cWord : ZMod (F.order d)) * sk)
  have hleft := F.advantage_bind_sampleExp_triple_le n d k
  have hright : Game.advantage
      ((PMF.uniformOfFintype _).bind fun sk => (PMF.uniformOfFintype _).bind fun b =>
        (PMF.uniformOfFintype _).bind fun r => k sk b r)
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (dleqVRFToDDH F chalLen A n d))) ≤ 1 / 2 ^ n := by
    have hswap :
        ((PMF.uniformOfFintype _).bind fun sk => (PMF.uniformOfFintype _).bind fun b =>
          (PMF.uniformOfFintype _).bind fun r => k sk b r) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (BitString.uniformList (chalLen n)).bind fun cWord =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
                simContinuation F chalLen A n d (sk • F.generator d) (b • F.generator d)
                  ((sk * b) • F.generator d) cWord z := by
      dsimp only [k]
      pmf_swap with sk b cWord
      relabel_uniform (Equiv.addRight ((ofBits cWord : ZMod (F.order d)) * sk))
    rw [hswap, Game.advantage_comm]
    simp only [ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds
    exact advantage_dleqVRFToDDH_ideal_le F chalLen A n d _ _ _
  calc Game.advantage _ _
      ≤ 3 / (2 : ℝ≥0) ^ n + 1 / 2 ^ n :=
        (Game.advantage_triangle _ _ _).trans (add_le_add hleft hright)
    _ = 4 / 2 ^ n := by rw [← add_div]; norm_num

private theorem advantage_dleqVRFRandomWordGame_ddhRandomGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRandomWordGame F setup chalLen A n)
      (F.ddhRandomGame setup (dleqVRFToDDH F chalLen A) n) ≤ 3 / 2 ^ n := by
  rw [F.ddhRandomGame_eq]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simpa only [dleqVRFKeyGen, dleqVRFToDDH, ddhRandomExperiment, F.smul_encode,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.pure_bind] using
    F.advantage_bind_sampleExp_triple_le n d fun sk b rγ =>
      ProbComp.eval (dleqVRFToDDH F chalLen A n d
        (sk • F.generator d) (b • F.generator d) (rγ • F.generator d))

/-- **Concrete single-challenge, random-input, non-adaptive programmable-ROM DLEQ-VRF
pseudorandomness bound under DDH**: for every `OracleDistinguisher` `A` (even unbounded), its
advantage between `dleqVRFRealWordGame` and `dleqVRFRandomWordGame` is at most the DDH advantage of
the certified reduction `dleqVRFToDDH F chalLen A` plus `7 / 2 ^ n` (accounting for approximate
fair-coin exponent sampling via `F.sampleExp n d`). -/
theorem advantage_dleqVRFRealWordGame_randomWordGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
      (dleqVRFRandomWordGame F setup chalLen A n) ≤
    Game.advantage (F.ddhRealGame setup (dleqVRFToDDH F chalLen A) n)
      (F.ddhRandomGame setup (dleqVRFToDDH F chalLen A) n) + 7 / 2 ^ n := by
  have h1 := advantage_dleqVRFRealWordGame_ddhRealGame_le F setup chalLen A n
  have h2 := advantage_dleqVRFRandomWordGame_ddhRandomGame_le F setup chalLen A n
  have hmid : Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
        (dleqVRFRandomWordGame F setup chalLen A n) ≤
      4 / 2 ^ n + Game.advantage (F.ddhRealGame setup (dleqVRFToDDH F chalLen A) n)
        (F.ddhRandomGame setup (dleqVRFToDDH F chalLen A) n) + 3 / 2 ^ n := by
    game_trans using [h1, le_rfl, h2]
  exact hmid.trans_eq (by rw [add_assoc, add_left_comm, ← add_div]; norm_num)

/-- **Single-challenge, random-input, non-adaptive programmable-ROM DLEQ-VRF pseudorandomness
under DDH** (original asymptotic statement over `PrimeOrderGroupFamily`, scoped to a single random
group input with no evaluation oracle on other inputs, no pre-challenge random-oracle queries, and
no input-to-group hash): whenever `F.DDH setup` holds and `chalLen` is unary-polytime, every
uniform strict oracle-PPT distinguisher `A` has negligible advantage between `dleqVRFRealWordGame`
and `dleqVRFRandomWordGame`. -/
theorem dleqVRFWord_singleChallenge_pseudorandom_of_ddh {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {chalLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hchal : ComputableInPolyTime chalLen encUnary encUnary) :
    Game.Indistinguishable (dleqVRFRealWordGame F setup chalLen)
      (dleqVRFRandomWordGame F setup chalLen) (IsOraclePPT encBool) := by
  intro A hA
  have hddh := hDDH _ (isPPT_dleqVRFToDDH hchal hA)
  negligible using advantage_dleqVRFRealWordGame_randomWordGame_le F setup chalLen A

end Cslib.Crypto.Protocols.DLEQVRF
