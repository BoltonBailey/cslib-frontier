/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Adaptive random-oracle security of word-level Diffie–Hellman PSI

This module formalizes semi-honest static-corruption security in the adaptive random-oracle model
(ROM) for two-message and three-message word-level Diffie–Hellman Private Set Intersection
(`DH-PSI`, classically attributed to Meadows (1986) and Huberman–Franklin–Hogg (1999), primary
papers not consulted at source) over any `DecodablePrimeOrderGroupFamily` `F`, under `F.DDH setup`.

## Adaptive ROM semi-honest model

An environment `DHPSIEnvironment F.Desc V` runs in two uniform strict oracle-PPT stages sharing
one lazily sampled group-valued random oracle `dhpsiROOracle F d`:
1. `choose n d` queries `H` adaptively before outputting `(clientSet, serverSet, state)`.
2. The honest parties execute 2-message or 3-message word-level `DH-PSI` on
   `A₀ = dhpsiCanonWords choice.clientSet` and `B₀ = dhpsiCanonWords choice.serverSet` against the
   same oracle cache, using `PrimeOrderGroupFamily.sampleNonzeroExp` for exponents.
3. `guess ⟨n, d, state, view, clientOut, serverOut⟩` continues querying the same oracle cache and
   outputs a bit.

In the ideal world, a simulator `S` runs against the same oracle cache between `choose` and `guess`
and receives only the corrupted party's canonical input set, the peer's canonical set cardinality
`peerCard`, and (except for `DHPSIServerSimInput2` in 2-message `DH-PSI`, where the server gets
no output) the canonical intersection `dhpsiCanonInter A₀ B₀`.

## Proof architecture

Because the adaptive environment queries `H` before revealing `(A₀, B₀)`, queries to elements kept
exact (`K`, where the reduction must still simulate `secret • H(x) = t_x • U`) and elements
randomized (`S`, disjoint from `K`) are interleaved chronologically before `(K, S)` is fixed.
We reduce `Client2`, `Server2`, and `Server3` through one shared chronological 1-of-`Q_mid`
query-index DDH hybrid core, and derive `Client3` as a deterministic corollary of `Client2`.
No hardness assumption beyond `PrimeOrderGroupFamily.DDH` is introduced.

## References

Unregistered formalization; Meadows (1986) and Huberman–Franklin–Hogg (1999) were not consulted at
source.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal

/-! ### Adaptive ROM environment, view, and simulator encodings -/

/-- Framed bit-string encoding of `(1ⁿ, d)` pairs `(ℕ × Desc)`. -/
abbrev encDHPSISetupInput {Desc : Type} (encDesc : Desc ↪ List Bool) : ℕ × Desc ↪ List Bool :=
  encProd encUnary encDesc

/-- Framed bit-string encoding of double-blinded word lists. -/
abbrev encDHPSIDoubleBlindedWords : List DHPSIDoubleBlindedWord ↪ List Bool :=
  encList encDHPSIDoubleBlindedWord

/-- Input and auxiliary state chosen adaptively by an environment after querying the random
oracle. -/
@[ext] structure DHPSIChoice where
  /-- Client input set words. -/
  clientSet : List (List Bool)
  /-- Server input set words. -/
  serverSet : List (List Bool)
  /-- Private environment state passed to the distinguishing stage. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIChoice`. -/
enc_structure encDHPSIChoice : DHPSIChoice where
  clientSet : (encList encBits), serverSet : (encList encBits), state : encBits

/-- Corrupted client's view in 2-message word-level `DH-PSI`. -/
@[ext] structure DHPSIClientView2 where
  /-- Canonicalized client input words `dhpsiCanonWords clientSet`. -/
  clientSet : List (List Bool)
  /-- Client's secret key exponent `α`. -/
  keyExp : ℕ
  /-- Server's Round 2 response `(echoed, serverBlinded)`. -/
  response : DHPSIServerResponseWord
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIClientView2`. -/
enc_structure encDHPSIClientView2 : DHPSIClientView2 where
  clientSet : (encList encBits), keyExp : encNat, response : encDHPSIServerResponseWord

/-- Corrupted server's view in 2-message word-level `DH-PSI`. -/
@[ext] structure DHPSIServerView2 where
  /-- Canonicalized server input words `dhpsiCanonWords serverSet`. -/
  serverSet : List (List Bool)
  /-- Server's secret key exponent `β`. -/
  keyExp : ℕ
  /-- Client's Round 1 message. -/
  clientMsg : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIServerView2`. -/
enc_structure encDHPSIServerView2 : DHPSIServerView2 where
  serverSet : (encList encBits), keyExp : encNat, clientMsg : (encList encBits)

/-- Corrupted client's view in 3-message word-level `DH-PSI`. -/
@[ext] structure DHPSIClientView3 where
  /-- Canonicalized client input words `dhpsiCanonWords clientSet`. -/
  clientSet : List (List Bool)
  /-- Client's secret key exponent `α`. -/
  keyExp : ℕ
  /-- Server's Round 2 response. -/
  response : DHPSIServerResponseWord
  /-- Client's outgoing Round 3 echoed pairs. -/
  clientEcho : List DHPSIDoubleBlindedWord
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIClientView3`. -/
enc_structure encDHPSIClientView3 : DHPSIClientView3 where
  clientSet : (encList encBits), keyExp : encNat, response : encDHPSIServerResponseWord,
  clientEcho : encDHPSIDoubleBlindedWords

/-- Corrupted server's view in 3-message word-level `DH-PSI`. -/
@[ext] structure DHPSIServerView3 where
  /-- Canonicalized server input words `dhpsiCanonWords serverSet`. -/
  serverSet : List (List Bool)
  /-- Server's secret key exponent `β`. -/
  keyExp : ℕ
  /-- Client's Round 1 message. -/
  clientMsg : List (List Bool)
  /-- Client's Round 3 double-blinded pairs. -/
  clientEcho : List DHPSIDoubleBlindedWord
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIServerView3`. -/
enc_structure encDHPSIServerView3 : DHPSIServerView3 where
  serverSet : (encList encBits), keyExp : encNat, clientMsg : (encList encBits),
  clientEcho : encDHPSIDoubleBlindedWords

/-- Input passed to an environment's second distinguishing stage. -/
@[ext] structure DHPSIGuessInput (Desc V : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group family description `d`. -/
  groupParameters : Desc
  /-- Auxiliary state passed from the input-selection stage. -/
  state : List Bool
  /-- Corrupted party's protocol view. -/
  view : V
  /-- Client's delivered output words. -/
  clientOutput : List (List Bool)
  /-- Server's delivered output words. -/
  serverOutput : List (List Bool)
  deriving DecidableEq

section GuessInputEnc

variable {Desc V : Type}

/-- Framed bit-string encoding of `DHPSIGuessInput`, with `secParam` in unary. -/
enc_structure encDHPSIGuessInput (encDesc : Desc ↪ List Bool) (encV : V ↪ List Bool) :
    DHPSIGuessInput Desc V where
  secParam : encUnary, groupParameters : encDesc, state : encBits, view : encV,
  clientOutput : (encList encBits), serverOutput : (encList encBits)

end GuessInputEnc

/-- Two-stage adaptive random-oracle environment for word-level `DH-PSI`. -/
structure DHPSIEnvironment (Desc V : Type) where
  /-- Adaptive input-selection stage with access to `H`. -/
  choose : ℕ → Desc → FunctionOracleComp Unit DHPSIChoice
  /-- Distinguishing stage with access to the same `H` cache. -/
  guess : DHPSIGuessInput Desc V → FunctionOracleComp Unit Bool

/-- An environment is uniform strict oracle PPT when both stages are `IsOraclePPTOn`. -/
@[expose] def DHPSIEnvironment.IsPPT {Desc V : Type} (encDesc : Desc ↪ List Bool)
    (encV : V ↪ List Bool) (Z : DHPSIEnvironment Desc V) : Prop :=
  IsOraclePPTOn (encDHPSISetupInput encDesc) encDHPSIChoice (fun p => Z.choose p.1 p.2) ∧
    IsOraclePPTOn (encDHPSIGuessInput encDesc encV) encBool Z.guess

/-- Corrupted-client simulator input (shared by 2-message and 3-message `DH-PSI`). -/
@[ext] structure DHPSIClientSimInput (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group family description `d`. -/
  groupParameters : Desc
  /-- Canonicalized client set `A₀`. -/
  clientSet : List (List Bool)
  /-- Canonicalized intersection `dhpsiCanonInter A₀ B₀`. -/
  intersection : List (List Bool)
  /-- Canonicalized server set cardinality `B₀.length`. -/
  peerCard : ℕ
  deriving DecidableEq

section SimInputEnc

variable {Desc : Type}

/-- Framed bit-string encoding of `DHPSIClientSimInput`, with `secParam` and `peerCard` in unary. -/
enc_structure encDHPSIClientSimInput (encDesc : Desc ↪ List Bool) : DHPSIClientSimInput Desc where
  secParam : encUnary, groupParameters : encDesc, clientSet : (encList encBits),
  intersection : (encList encBits), peerCard : encUnary

/-- Corrupted-server simulator input for 2-message `DH-PSI`: leaks only `B₀` and `A₀.length`. -/
@[ext] structure DHPSIServerSimInput2 (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group family description `d`. -/
  groupParameters : Desc
  /-- Canonicalized server set `B₀`. -/
  serverSet : List (List Bool)
  /-- Canonicalized client set cardinality `A₀.length`. -/
  peerCard : ℕ
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIServerSimInput2`. -/
enc_structure encDHPSIServerSimInput2 (encDesc : Desc ↪ List Bool) :
    DHPSIServerSimInput2 Desc where
  secParam : encUnary, groupParameters : encDesc, serverSet : (encList encBits),
  peerCard : encUnary

/-- Corrupted-server simulator input for 3-message `DH-PSI`. -/
@[ext] structure DHPSIServerSimInput3 (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group family description `d`. -/
  groupParameters : Desc
  /-- Canonicalized server set `B₀`. -/
  serverSet : List (List Bool)
  /-- Canonicalized intersection `dhpsiCanonInter A₀ B₀`. -/
  intersection : List (List Bool)
  /-- Canonicalized client set cardinality `A₀.length`. -/
  peerCard : ℕ
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIServerSimInput3`. -/
enc_structure encDHPSIServerSimInput3 (encDesc : Desc ↪ List Bool) :
    DHPSIServerSimInput3 Desc where
  secParam : encUnary, groupParameters : encDesc, serverSet : (encList encBits),
  intersection : (encList encBits), peerCard : encUnary

end SimInputEnc

/-! ### Group random oracle, real/ideal games, and security predicates -/

section Games

variable (F : DecodablePrimeOrderGroupFamily)

/-- Polynomial-time-computable bit-length bound covering `F.encode d x` for all `x : F.Carrier d`.
-/
@[expose] noncomputable def dhpsiHashLen (d : F.Desc) : ℕ :=
  let c := F.exists_length_encode_le.choose
  let k := F.exists_length_encode_le.choose_spec.choose
  c * ((F.encDesc d).length + 1) ^ k

/-- Every group-element encoding has bit-length at most `dhpsiHashLen F d`. -/
theorem length_encode_le_dhpsiHashLen (d : F.Desc) (x : F.Carrier d) :
    (F.encode d x).length ≤ dhpsiHashLen F d :=
  F.exists_length_encode_le.choose_spec.choose_spec d x

private theorem computableInPolyTime_dhpsiHashLen {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} (hd : ComputableInPolyTime d encIn F.encDesc) :
    ComputableInPolyTime (fun c => dhpsiHashLen F (d c)) encIn encUnary := by
  unfold dhpsiHashLen
  let c := F.exists_length_encode_le.choose
  let k := F.exists_length_encode_le.choose_spec.choose
  have hlen : ComputableInPolyTime (fun a => (F.encDesc (d a)).length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  exact (ComputableInPolyTime.const (encOut := encUnary) c).unary_mul'
    ((ComputableInPolyTime.unary_pow k).comp
      (hlen.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)))

/-- Lazily sampled group-valued random oracle returning encoded uniform multiples
`t • F.generator d` in `F.Carrier d`. -/
@[expose] noncomputable def dhpsiROOracle (d : F.Desc) :
    Unit × List Bool → StateT (List ((Unit × List Bool) × List Bool)) PMF (List Bool) :=
  memoize fun _ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t => F.encode d (t • F.generator d)

/-- Real-world adaptive ROM game for a corrupted client in 2-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiClient2RealGame (setup : ℕ → PMF F.Desc)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let α ← ProbComp.eval (F.sampleNonzeroExp n d)
    let β ← ProbComp.eval (F.sampleNonzeroExp n d)
    let (hA, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let (resp, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
    let clientOut := dhpsiClientFinalizeWord F d α hA resp
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, ⟨A₀, α, resp⟩, clientOut, []⟩) st₂).map Prod.fst

/-- Ideal-world adaptive ROM game for a corrupted client in 2-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiClient2IdealGame (setup : ℕ → PMF F.Desc)
    (S : DHPSIClientSimInput F.Desc → FunctionOracleComp Unit DHPSIClientView2)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let inter := dhpsiCanonInter A₀ B₀
    let (view, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (S ⟨n, d, A₀, inter, B₀.length⟩) st₀
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, view, inter, []⟩) st₁).map Prod.fst

/-- Adaptive ROM semi-honest client security for 2-message word-level `DH-PSI`. -/
@[expose] def DHPSIClient2Secure (setup : ℕ → PMF F.Desc) : Prop :=
  ∃ S : DHPSIClientSimInput F.Desc → FunctionOracleComp Unit DHPSIClientView2,
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView2 S ∧
      ∀ Z : DHPSIEnvironment F.Desc DHPSIClientView2,
        Z.IsPPT F.encDesc encDHPSIClientView2 →
          Negligible fun n =>
            Game.advantage (dhpsiClient2RealGame F setup Z n)
              (dhpsiClient2IdealGame F setup S Z n)

/-- Real-world adaptive ROM game for a corrupted client in 3-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiClient3RealGame (setup : ℕ → PMF F.Desc)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView3) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let α ← ProbComp.eval (F.sampleNonzeroExp n d)
    let β ← ProbComp.eval (F.sampleNonzeroExp n d)
    let (hA, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let (hB, st₂) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
    let resp : DHPSIServerResponseWord :=
      ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (hB.map Prod.snd)⟩
    let clientOut := dhpsiClientFinalizeWord F d α hA resp
    let echoed₂ := dhpsiClientRound3Word F d α resp
    let serverOut := dhpsiServerFinalizeWord F d β hB echoed₂ msg₁
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, ⟨A₀, α, resp, echoed₂⟩, clientOut, serverOut⟩) st₂).map
      Prod.fst

/-- Ideal-world adaptive ROM game for a corrupted client in 3-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiClient3IdealGame (setup : ℕ → PMF F.Desc)
    (S : DHPSIClientSimInput F.Desc → FunctionOracleComp Unit DHPSIClientView3)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView3) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let inter := dhpsiCanonInter A₀ B₀
    let (view, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (S ⟨n, d, A₀, inter, B₀.length⟩) st₀
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, view, inter, inter⟩) st₁).map Prod.fst

/-- Adaptive ROM semi-honest client security for 3-message word-level `DH-PSI`. -/
@[expose] def DHPSIClient3Secure (setup : ℕ → PMF F.Desc) : Prop :=
  ∃ S : DHPSIClientSimInput F.Desc → FunctionOracleComp Unit DHPSIClientView3,
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView3 S ∧
      ∀ Z : DHPSIEnvironment F.Desc DHPSIClientView3,
        Z.IsPPT F.encDesc encDHPSIClientView3 →
          Negligible fun n =>
            Game.advantage (dhpsiClient3RealGame F setup Z n)
              (dhpsiClient3IdealGame F setup S Z n)

/-- Real-world adaptive ROM game for a corrupted server in 2-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiServer2RealGame (setup : ℕ → PMF F.Desc)
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let α ← ProbComp.eval (F.sampleNonzeroExp n d)
    let β ← ProbComp.eval (F.sampleNonzeroExp n d)
    let (hA, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let (resp, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
    let clientOut := dhpsiClientFinalizeWord F d α hA resp
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁⟩, clientOut, []⟩) st₂).map Prod.fst

/-- Ideal-world adaptive ROM game for a corrupted server in 2-message `DH-PSI`: the simulator
receives only `B₀` and `A₀.length`, without `inter`. -/
@[expose] noncomputable def dhpsiServer2IdealGame (setup : ℕ → PMF F.Desc)
    (S : DHPSIServerSimInput2 F.Desc → FunctionOracleComp Unit DHPSIServerView2)
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let inter := dhpsiCanonInter A₀ B₀
    let (view, st₁) ← ProbOracleComp.runWith (dhpsiROOracle F d) (S ⟨n, d, B₀, A₀.length⟩) st₀
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, view, inter, []⟩) st₁).map Prod.fst

/-- Adaptive ROM semi-honest server security for 2-message word-level `DH-PSI`. -/
@[expose] def DHPSIServer2Secure (setup : ℕ → PMF F.Desc) : Prop :=
  ∃ S : DHPSIServerSimInput2 F.Desc → FunctionOracleComp Unit DHPSIServerView2,
    IsOraclePPTOn (encDHPSIServerSimInput2 F.encDesc) encDHPSIServerView2 S ∧
      ∀ Z : DHPSIEnvironment F.Desc DHPSIServerView2,
        Z.IsPPT F.encDesc encDHPSIServerView2 →
          Negligible fun n =>
            Game.advantage (dhpsiServer2RealGame F setup Z n)
              (dhpsiServer2IdealGame F setup S Z n)

/-- Real-world adaptive ROM game for a corrupted server in 3-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiServer3RealGame (setup : ℕ → PMF F.Desc)
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let α ← ProbComp.eval (F.sampleNonzeroExp n d)
    let β ← ProbComp.eval (F.sampleNonzeroExp n d)
    let (hA, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let (hB, st₂) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
    let resp : DHPSIServerResponseWord :=
      ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (hB.map Prod.snd)⟩
    let clientOut := dhpsiClientFinalizeWord F d α hA resp
    let echoed₂ := dhpsiClientRound3Word F d α resp
    let serverOut := dhpsiServerFinalizeWord F d β hB echoed₂ msg₁
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁, echoed₂⟩, clientOut, serverOut⟩) st₂).map
      Prod.fst

/-- Ideal-world adaptive ROM game for a corrupted server in 3-message `DH-PSI`. -/
@[expose] noncomputable def dhpsiServer3IdealGame (setup : ℕ → PMF F.Desc)
    (S : DHPSIServerSimInput3 F.Desc → FunctionOracleComp Unit DHPSIServerView3)
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
    let A₀ := dhpsiCanonWords choice.clientSet
    let B₀ := dhpsiCanonWords choice.serverSet
    let inter := dhpsiCanonInter A₀ B₀
    let (view, st₁) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (S ⟨n, d, B₀, inter, A₀.length⟩) st₀
    (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, choice.state, view, inter, inter⟩) st₁).map Prod.fst

/-- Adaptive ROM semi-honest server security for 3-message word-level `DH-PSI`. -/
@[expose] def DHPSIServer3Secure (setup : ℕ → PMF F.Desc) : Prop :=
  ∃ S : DHPSIServerSimInput3 F.Desc → FunctionOracleComp Unit DHPSIServerView3,
    IsOraclePPTOn (encDHPSIServerSimInput3 F.encDesc) encDHPSIServerView3 S ∧
      ∀ Z : DHPSIEnvironment F.Desc DHPSIServerView3,
        Z.IsPPT F.encDesc encDHPSIServerView3 →
          Negligible fun n =>
            Game.advantage (dhpsiServer3RealGame F setup Z n)
              (dhpsiServer3IdealGame F setup S Z n)

end Games

/-! ### Layer 2: Random-oracle, canonical-list, replay, and PPT-oracle primitives -/

section Helpers

private theorem runWith_dhpsiServerRound2Word_eq (F : DecodablePrimeOrderGroupFamily)
    (limit : ℕ) (d : F.Desc) (β : ℕ) (msg₁ B : List (List Bool))
    {Store : Type} (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store)
    {γ : Type} (k : DHPSIServerResponseWord → Store → PMF γ) :
    (ProbOracleComp.runWith oracle (dhpsiServerRound2Word F limit d β msg₁ B) s).bind
        (fun p => k p.1 p.2) =
      (ProbOracleComp.runWith oracle (dhpsiQueryHashes limit B) s).bind fun p =>
        k ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (p.1.map Prod.snd)⟩ p.2 := by
  simp only [dhpsiServerRound2Word, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]

private theorem memoize_bind_of_none {Query Digest α : Type} [BEq Query]
    (ν : Query → PMF Digest) {q : Query} {c : List (Query × Digest)} (h : c.lookup q = none)
    (f : Digest × List (Query × Digest) → PMF α) :
    (memoize ν q c).bind f = (ν q).bind fun v => f (v, (q, v) :: c) := by
  simp [memoize, h, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]

private theorem memoize_bind_of_some {Query Digest α : Type} [BEq Query]
    (ν : Query → PMF Digest) {q : Query} {c : List (Query × Digest)} {v : Digest}
    (h : c.lookup q = some v) (f : Digest × List (Query × Digest) → PMF α) :
    (memoize ν q c).bind f = f (v, c) := by
  simp [memoize, h, PMF.monad_pure_eq_pure, PMF.pure_bind]

private theorem lookup_cons_cons_comm {Query Digest : Type} [BEq Query] [LawfulBEq Query]
    {q q' : Query} (hne : q' ≠ q) (v w : Digest) (c : List (Query × Digest)) :
    ∀ k, ((q, v) :: (q', w) :: c).lookup k = ((q', w) :: (q, v) :: c).lookup k := by
  intro k
  by_cases h1 : k = q
  · subst h1; simp [List.lookup, beq_false_of_ne hne.symm]
  · by_cases h2 : k = q'
    · subst h2; simp [List.lookup, beq_false_of_ne hne]
    · simp [List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

/-! ### ZMod-valued RO representation and birthday collisions -/

private noncomputable def dhpsiZModOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    Unit × List Bool →
      StateT (List ((Unit × List Bool) × ZMod (F.order d))) PMF (ZMod (F.order d)) :=
  memoize fun _ => PMF.uniformOfFintype (ZMod (F.order d))

private noncomputable def dhpsiEncodeCache (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : List ((Unit × List Bool) × ZMod (F.order d))) : List ((Unit × List Bool) × List Bool) :=
  c.map fun p => (p.1, F.encode d (p.2 • F.generator d))

private theorem runWith_dhpsiZModOracle_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (program : FunctionOracleComp Unit α)
    (c : List ((Unit × List Bool) × ZMod (F.order d))) :
    (ProbOracleComp.runWith (dhpsiZModOracle F d)
      (OracleComp.interpret (sumHandler
        (fun m => ProbOracleComp.sample (spec := fun _ : Unit × List Bool => ZMod (F.order d))
          (ProbComp.unifFin m))
        (fun q : Unit × List Bool => (fun t : ZMod (F.order d) =>
          F.encode d (t • F.generator d)) <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => ZMod (F.order d)) q)) program) c).map
      (fun p => (p.1, dhpsiEncodeCache F d p.2)) =
      ProbOracleComp.runWith (dhpsiROOracle F d) program (dhpsiEncodeCache F d c) := by
  refine ProbOracleComp.runWith_map_response_state
    (fun _ t => F.encode d (t • F.generator d)) (dhpsiZModOracle F d) (dhpsiROOracle F d)
    (dhpsiEncodeCache F d) ?_ program c
  intro q s
  rcases h : s.lookup q with _ | t
  · have h' : (dhpsiEncodeCache F d s).lookup q = none := by
      rw [dhpsiEncodeCache, List.lookup_map_snd s (fun t => F.encode d (t • F.generator d)) q, h]
      rfl
    simp only [dhpsiZModOracle, dhpsiROOracle, memoize, h, h']
    simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, dhpsiEncodeCache]
  · have h' : (dhpsiEncodeCache F d s).lookup q = some (F.encode d (t • F.generator d)) := by
      rw [dhpsiEncodeCache, List.lookup_map_snd s (fun t => F.encode d (t • F.generator d)) q, h]
      rfl
    simp [dhpsiZModOracle, dhpsiROOracle, memoize, h, h']

private noncomputable def dhpsiPrefixComp (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (includeB : Bool) (n : ℕ)
    (d : F.Desc) :
    FunctionOracleComp Unit
      (DHPSIChoice × List (List Bool × List Bool) × List (List Bool × List Bool)) := do
  let choice ← choose n d
  let hA ← dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords choice.clientSet)
  if includeB then
    let hB ← dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords choice.serverSet)
    return (choice, hA, hB)
  else
    return (choice, hA, [])

private theorem hasOutputCollision_dhpsiEncodeCache_iff (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (c : List ((Unit × List Bool) × ZMod (F.order d))) :
    HasOutputCollision (dhpsiEncodeCache F d c) ↔ HasOutputCollision c := by
  have hinj : Function.Injective fun t : ZMod (F.order d) => F.encode d (t • F.generator d) :=
    (F.encode_injective d).comp (F.smul_generator_injective d)
  unfold HasOutputCollision
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, hne, heq⟩
    simp only [dhpsiEncodeCache, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨p₁, hp₁, rfl⟩
    rcases he₂ with ⟨p₂, hp₂, rfl⟩
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hinj heq⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
    refine ⟨(p₁.1, F.encode d (p₁.2 • F.generator d)),
      List.mem_map_of_mem hp₁, (p₂.1, F.encode d (p₂.2 • F.generator d)),
      List.mem_map_of_mem hp₂, hne, ?_⟩
    exact congrArg (fun t => F.encode d (t • F.generator d)) heq

private theorem toOuterMeasure_hasOutputCollision_dhpsiROOracle_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {α : Type}
    {program : FunctionOracleComp Unit α} {q : ℕ} (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) program []).toOuterMeasure
        {x | HasOutputCollision x.2} ≤ (q.choose 2 : ℝ≥0∞) / F.order d := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let lifted : ProbOracleComp (fun _ : Unit × List Bool => ZMod (F.order d)) α :=
    OracleComp.interpret (sumHandler
      (fun m => ProbOracleComp.sample (spec := fun _ : Unit × List Bool => ZMod (F.order d))
        (ProbComp.unifFin m))
      (fun r : Unit × List Bool => (fun t : ZMod (F.order d) =>
        F.encode d (t • F.generator d)) <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => ZMod (F.order d)) r)) program
  have hqb : lifted.IsQueryBounded q := by
    refine hq.interpret fun op => ?_
    cases op with
    | inl m =>
      simpa using ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin m)
    | inr r =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (by
        simpa [ProbOracleComp.query] using
          IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr r))
  have heq : ProbOracleComp.runWith (dhpsiROOracle F d) program [] =
      (ProbOracleComp.runWith (dhpsiZModOracle F d) lifted []).map
        (fun p => (p.1, dhpsiEncodeCache F d p.2)) := by
    simpa [dhpsiEncodeCache] using (runWith_dhpsiZModOracle_eq F d program []).symm
  rw [heq, PMF.toOuterMeasure_map_apply]
  have hpre : (fun p : α × List ((Unit × List Bool) × ZMod (F.order d)) =>
      (p.1, dhpsiEncodeCache F d p.2)) ⁻¹' {x | HasOutputCollision x.2} =
      {x | HasOutputCollision x.2} := by
    ext ⟨_, c⟩
    exact hasOutputCollision_dhpsiEncodeCache_iff F d c
  rw [hpre]
  simpa only [dhpsiZModOracle, ZMod.card] using
    toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le
      (Query := Unit × List Bool) (Digest := ZMod (F.order d)) hqb

private theorem advantage_bind_noCollision_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (program : FunctionOracleComp Unit α) {q : ℕ} (hq : program.IsQueryBounded q)
    (k₁ k₂ : α → List ((Unit × List Bool) × List Bool) → Game)
    (heq : ∀ r st, (r, st) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) program []).support →
      ¬ HasOutputCollision st → k₁ r st = k₂ r st) :
    Game.advantage
      ((ProbOracleComp.runWith (dhpsiROOracle F d) program []).bind fun p => k₁ p.1 p.2)
      ((ProbOracleComp.runWith (dhpsiROOracle F d) program []).bind fun p => k₂ p.1 p.2) ≤
      (q.choose 2 : ℝ≥0) / F.order d := by
  classical
  let μ := ProbOracleComp.runWith (dhpsiROOracle F d) program []
  let err : α × List ((Unit × List Bool) × List Bool) → Game :=
    fun p => PMF.pure (decide (HasOutputCollision p.2))
  have herr_true : (μ.bind err) true = μ.toOuterMeasure {p | HasOutputCollision p.2} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : HasOutputCollision p.2 <;> simp [err, hp]
  have hpt : ∀ p ∈ μ.support,
      k₁ p.1 p.2 true ≤ k₂ p.1 p.2 true + err p true ∧
        k₂ p.1 p.2 true ≤ k₁ p.1 p.2 true + err p true := by
    intro ⟨r, st⟩ hmem
    by_cases hc : HasOutputCollision st
    · have h1 : k₁ r st true ≤ 1 := PMF.coe_le_one _ _
      have h2 : k₂ r st true ≤ 1 := PMF.coe_le_one _ _
      simp only [err, hc, decide_true, PMF.pure_apply, ↓reduceIte]
      exact ⟨h1.trans le_add_self, h2.trans le_add_self⟩
    · rw [heq r st hmem hc]
      exact ⟨le_self_add, le_self_add⟩
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top (μ.bind err) true)
    (Probability.PMF.bind_apply_le_add_on_support μ true fun p hp => (hpt p hp).1)
    (Probability.PMF.bind_apply_le_add_on_support μ true fun p hp => (hpt p hp).2)
  have hadv' : Game.advantage (μ.bind fun p => k₁ p.1 p.2) (μ.bind fun p => k₂ p.1 p.2) ≤
      Game.succProbability (μ.bind err) :=
    NNReal.coe_le_coe.mp (by simpa only [Game.coe_succProbability] using hadv)
  have hfail : Game.succProbability (μ.bind err) ≤ (q.choose 2 : ℝ≥0) / F.order d := by
    rw [Game.succProbability, herr_true]
    have hne : (q.choose 2 : ℝ≥0∞) / F.order d ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
    have hto : ((q.choose 2 : ℝ≥0∞) / F.order d).toNNReal =
        (q.choose 2 : ℝ≥0) / F.order d := by
      simp [ENNReal.toNNReal_div]
    exact (ENNReal.toNNReal_mono hne
      (toOuterMeasure_hasOutputCollision_dhpsiROOracle_le F d hq)).trans_eq hto
  exact hadv'.trans hfail

/-! ### Cache recovery of `H` and exact word-level finalization under no collision -/

private def dhpsiROInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) : Prop :=
  (s.map Prod.fst).Nodup ∧ ∀ p ∈ s, ∃ t : ZMod (F.order d), p.2 = F.encode d (t • F.generator d)

private theorem dhpsiROInv_step (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (q : Unit × List Bool) (s : List ((Unit × List Bool) × List Bool)) (hs : dhpsiROInv F d s) :
    ∀ r ∈ (dhpsiROOracle F d q s).support,
      dhpsiROInv F d r.2 ∧ (q, r.1) ∈ r.2 ∧ (∀ p ∈ s, p ∈ r.2) := by
  intro ⟨w, s'⟩ hmem
  cases hl : s.lookup q with
  | some v =>
    simp only [dhpsiROOracle, memoize, hl, PMF.monad_pure_eq_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hs, List.mem_of_lookup_eq_some hl, fun _ hp => hp⟩
  | none =>
    simp only [dhpsiROOracle, memoize, hl, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.support_bind, PMF.support_map,
      PMF.support_pure, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff,
      PMF.mem_support_uniformOfFintype, true_and, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, ⟨t, rfl⟩, rfl, rfl⟩
    have hqn : q ∉ s.map Prod.fst := by
      intro hq
      rcases List.mem_map.mp hq with ⟨⟨k, v⟩, hkv, hkq⟩
      dsimp at hkq
      subst hkq
      exact absurd (List.lookup_eq_none_iff.mp hl (k, v) hkv) (by simp)
    refine ⟨⟨?_, ?_⟩, List.mem_cons_self, fun p hp => List.mem_cons_of_mem _ hp⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hqn, hs.1⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨t, rfl⟩
      · exact hs.2 p hp

private theorem dhpsiROInv_runWith (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {α : Type} (p : FunctionOracleComp Unit α) {s s' : List ((Unit × List Bool) × List Bool)}
    {res : α} (hs : dhpsiROInv F d s)
    (hmem : (res, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) p s).support) :
    dhpsiROInv F d s' ∧ ∀ e ∈ s, e ∈ s' :=
  ProbOracleComp.runWith_invariant (dhpsiROOracle F d)
    (fun s' => dhpsiROInv F d s' ∧ ∀ e ∈ s, e ∈ s')
    (fun q st ⟨hinv, hsub⟩ w smid hw =>
      let ⟨hinv', _, hstep⟩ := dhpsiROInv_step F d q st hinv (w, smid) hw
      ⟨hinv', fun e he => hstep e (hsub e he)⟩)
    p s ⟨hs, fun _ he => he⟩ res s' hmem

private theorem dhpsiQueryHashes_support_spec (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (xs : List (List Bool)) {s s' : List ((Unit × List Bool) × List Bool)}
    {pairs : List (List Bool × List Bool)} (hs : dhpsiROInv F d s)
    (hmem : (pairs, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) xs) s).support) :
    dhpsiROInv F d s' ∧ (∀ e ∈ s, e ∈ s') ∧ pairs.map Prod.fst = dhpsiCanonWords xs ∧
      ∀ p ∈ pairs, (((), p.1), p.2) ∈ s' := by
  unfold dhpsiQueryHashes at hmem
  suffices h : ∀ (ls : List (List Bool)) (s s' : List ((Unit × List Bool) × List Bool))
      (pairs : List (List Bool × List Bool)), dhpsiROInv F d s →
      (pairs, s') ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (ls.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
          ProbOracleComp.query ((), x))) s).support →
      dhpsiROInv F d s' ∧ (∀ e ∈ s, e ∈ s') ∧ pairs.map Prod.fst = ls ∧
        ∀ p ∈ pairs, (((), p.1), p.2) ∈ s' from
    h (dhpsiCanonWords xs) s s' pairs hs hmem
  intro ls
  induction ls with
  | nil =>
    intro s s' pairs hs hmem
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hs, fun _ he => he, rfl, fun _ h => by cases h⟩
  | cons x ls ih =>
    intro s s' pairs hs hmem
    simp only [List.mapM_cons, Functor.map_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.support_bind,
      Set.mem_iUnion, PMF.support_map, Set.mem_image] at hmem
    rcases hmem with ⟨_, ⟨⟨w, smid⟩, hw, rfl⟩, ⟨pairs', s''⟩, hrest, heq⟩
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at heq
    obtain ⟨hsmid, hmem_x, hsub1⟩ := dhpsiROInv_step F d ((), x) s hs (w, smid) hw
    obtain ⟨t, ht⟩ := hsmid.2 (((), x), w) hmem_x
    dsimp only at ht
    have htake : List.take (dhpsiHashLen F d) w = w :=
      List.take_of_length_le (ht ▸ length_encode_le_dhpsiHashLen F d (t • F.generator d))
    dsimp only [Prod.map, id] at hrest heq
    rw [htake] at heq
    simp only [Functor.map_map] at ih
    obtain ⟨hs'inv, hsub2, hmap, hpairs'⟩ := ih smid s'' pairs' hsmid hrest
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨hs'inv, fun e he => hsub2 e (hsub1 e he), by simp [hmap], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hsub2 (((), x), w) hmem_x
    · exact hpairs' p hp

private noncomputable def dhpsiCacheFunc (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) (x : List Bool) : F.Carrier d :=
  (F.decode d ((s.lookup ((), x)).getD (F.encode d 0))).getD 0

private theorem dhpsiCacheFunc_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {s : List ((Unit × List Bool) × List Bool)} (hs : dhpsiROInv F d s)
    {x w : List Bool} (hx : (((), x), w) ∈ s) :
    F.encode d (dhpsiCacheFunc F d s x) = w := by
  rw [dhpsiCacheFunc, (List.lookup_eq_some_iff_mem hs.1).mpr hx, Option.getD_some]
  obtain ⟨t, rfl⟩ := hs.2 (((), x), w) hx
  rw [F.decode_encode, Option.getD_some]

private theorem dhpsiQueryHashes_pairs_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (xs : List (List Bool)) {s' : List ((Unit × List Bool) × List Bool)}
    {pairs : List (List Bool × List Bool)} (hs : dhpsiROInv F d s')
    (hfst : pairs.map Prod.fst = dhpsiCanonWords xs)
    (hmem : ∀ p ∈ pairs, (((), p.1), p.2) ∈ s') :
    pairs = (dhpsiCanonWords xs).map fun x => (x, F.encode d (dhpsiCacheFunc F d s' x)) := by
  rw [← hfst, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hpi := List.getElem_mem hi
  simp only [List.getElem_map, Function.comp_apply]
  exact Prod.ext rfl (dhpsiCacheFunc_encode F d hs (hmem _ hpi)).symm

private theorem dhpsiCacheFunc_injOn_of_noCollision (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {s' : List ((Unit × List Bool) × List Bool)} (hs : dhpsiROInv F d s')
    (hnc : ¬ HasOutputCollision s') {A B : List (List Bool)}
    (hA : ∀ x ∈ A, ∃ w, (((), x), w) ∈ s') (hB : ∀ y ∈ B, ∃ w, (((), y), w) ∈ s') :
    ∀ x ∈ A, ∀ y ∈ B, dhpsiCacheFunc F d s' x = dhpsiCacheFunc F d s' y → x = y := by
  intro x hx y hy heq
  rcases hA x hx with ⟨wx, hwx⟩
  rcases hB y hy with ⟨wy, hwy⟩
  by_contra hxy
  have hcol : wx = wy := by
    rw [← dhpsiCacheFunc_encode F d hs hwx, ← dhpsiCacheFunc_encode F d hs hwy, heq]
  exact hnc ⟨(((), x), wx), hwx, (((), y), wy), hwy, fun h => hxy (Prod.ext_iff.mp h).2, hcol⟩

private theorem dhpsiNoCollision_finalize_inter (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (A B : List (List Bool))
    {s' : List ((Unit × List Bool) × List Bool)} {hA hB : List (List Bool × List Bool)}
    {α β : (ZMod (F.order d))ˣ}
    (hs : dhpsiROInv F d s') (hnc : ¬ HasOutputCollision s')
    (hAfst : hA.map Prod.fst = dhpsiCanonWords A)
    (hAmem : ∀ p ∈ hA, (((), p.1), p.2) ∈ s')
    (hBfst : hB.map Prod.fst = dhpsiCanonWords B)
    (hBmem : ∀ p ∈ hB, (((), p.1), p.2) ∈ s') :
    let msg₁ := dhpsiBlindWords F d (α : ZMod (F.order d)).val (hA.map Prod.snd)
    let resp : DHPSIServerResponseWord :=
      ⟨dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val msg₁,
        dhpsiBlindWords F d (β : ZMod (F.order d)).val (hB.map Prod.snd)⟩
    dhpsiClientFinalizeWord F d (α : ZMod (F.order d)).val hA resp = dhpsiCanonInter A B ∧
      dhpsiServerFinalizeWord F d (β : ZMod (F.order d)).val hB
        (dhpsiClientRound3Word F d (α : ZMod (F.order d)).val resp) msg₁ =
        dhpsiCanonInter A B := by
  have hAeq := dhpsiQueryHashes_pairs_eq F d A hs hAfst hAmem
  have hBeq := dhpsiQueryHashes_pairs_eq F d B hs hBfst hBmem
  have hmemA : ∀ x ∈ A, ∃ w, (((), x), w) ∈ s' := fun x hx => by
    have hx' : x ∈ hA.map Prod.fst := hAfst ▸ mem_dhpsiCanonWords.mpr hx
    rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
    exact ⟨p.2, hAmem p hp⟩
  have hmemB : ∀ y ∈ B, ∃ w, (((), y), w) ∈ s' := fun y hy => by
    have hy' : y ∈ hB.map Prod.fst := hBfst ▸ mem_dhpsiCanonWords.mpr hy
    rcases List.mem_map.mp hy' with ⟨p, hp, rfl⟩
    exact ⟨p.2, hBmem p hp⟩
  have hinj := dhpsiCacheFunc_injOn_of_noCollision F d hs hnc hmemA hmemB
  have h1 := dhpsiClientFinalizeWord_eq_inter F d (dhpsiCacheFunc F d s') α β A B hinj
  have h2 := dhpsiServerFinalizeWord_eq_inter F d (dhpsiCacheFunc F d s') α β A B hinj
  have hdb : dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
      (dhpsiBlindWords F d (α : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x => F.encode d (dhpsiCacheFunc F d s' x))) =
      dhpsiDoubleBlindWords F d (β : ZMod (F.order d)).val
        ((dhpsiCanonWords A).map fun x =>
          dhpsiBlindWord F d (α : ZMod (F.order d)).val
            (F.encode d (dhpsiCacheFunc F d s' x))) := by
    unfold dhpsiDoubleBlindWords dhpsiBlindWords
    refine congrArg (List.map _) (dhpsiCanonWords_eq_of_toFinset_eq ?_)
    ext w
    simp [List.mem_map, mem_dhpsiCanonWords]
  dsimp only
  rw [hAeq, hBeq]
  simp only [List.map_map, Function.comp_def] at h1 h2 ⊢
  refine ⟨?_, h2⟩
  rwa [hdb]

/-! ### Canonical set partitions, double-blind replay, and random element sampling -/

private theorem dhpsiCanonInter_dhpsiCanonInter_left (A B : List (List Bool)) :
    dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonInter (dhpsiCanonWords A)
      (dhpsiCanonWords B)) =
      dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonWords B) := by
  unfold dhpsiCanonInter
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_dhpsiCanonWords]
  tauto

private theorem dhpsiCanonInter_dhpsiCanonInter_right (A B : List (List Bool)) :
    dhpsiCanonInter (dhpsiCanonWords B) (dhpsiCanonInter (dhpsiCanonWords A)
      (dhpsiCanonWords B)) =
      dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonWords B) := by
  unfold dhpsiCanonInter
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_dhpsiCanonWords]
  tauto

private theorem length_sub_dhpsiCanonInter_eq_length_diff (A B : List (List Bool)) :
    (dhpsiCanonWords B).length -
        (dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonWords B)).length =
      (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).length := by
  let sA := (dhpsiCanonWords A).toFinset
  let sB := (dhpsiCanonWords B).toFinset
  have hB : (dhpsiCanonWords B).length = sB.card :=
    (List.toFinset_card_of_nodup (nodup_dhpsiCanonWords B)).symm
  have hI : (dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonWords B)).length =
      (sB ∩ sA).card := by
    rw [← List.toFinset_card_of_nodup (nodup_dhpsiCanonInter _ _)]
    congr 1; ext x; simp [sA, sB]; tauto
  have hD : (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).length =
      (sB \ sA).card := by
    rw [← List.toFinset_card_of_nodup (nodup_dhpsiCanonDiff _ _)]
    congr 1; ext x; simp [sA, sB]
  rw [hB, hI, hD]
  have hpart := Finset.card_inter_add_card_sdiff sB sA
  omega

private theorem dhpsiBlindWords_eq_inter_diff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (H : List Bool → List Bool) (A B : List (List Bool)) :
    dhpsiBlindWords F d e ((dhpsiCanonWords B).map H) =
      dhpsiCanonWords
        (dhpsiBlindWords F d e
            (((dhpsiCanonWords A).filter fun x =>
              decide (x ∈ dhpsiCanonInter (dhpsiCanonWords A) (dhpsiCanonWords B))).map H) ++
          (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).map fun y =>
            dhpsiBlindWord F d e (H y)) := by
  unfold dhpsiBlindWords
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext w
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, mem_dhpsiCanonWords,
    List.mem_filter, decide_eq_true_eq, mem_dhpsiCanonInter, mem_dhpsiCanonDiff]
  constructor
  · rintro ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
    by_cases hyA : y ∈ A
    · left; exact ⟨H y, ⟨y, ⟨hyA, hyA, hyB⟩, rfl⟩, rfl⟩
    · right; exact ⟨y, ⟨hyB, hyA⟩, rfl⟩
  · rintro (⟨_, ⟨y, ⟨_, -, hyB⟩, rfl⟩, rfl⟩ | ⟨y, ⟨hyB, _⟩, rfl⟩)
    · exact ⟨H y, ⟨y, hyB, rfl⟩, rfl⟩
    · exact ⟨H y, ⟨y, hyB, rfl⟩, rfl⟩

private def dhpsiReplayDoubleBlind (pairs : List DHPSIDoubleBlindedWord)
    (xs : List (List Bool)) : List DHPSIDoubleBlindedWord :=
  xs.map fun u => (pairs.find? fun p => p.inputWord == u).getD ⟨u, []⟩

@[fun_prop] private theorem computableInPolyTime_dhpsiReplayDoubleBlind {γ : Type}
    {encIn : γ ↪ List Bool} {pairs : γ → List DHPSIDoubleBlindedWord}
    {xs : γ → List (List Bool)}
    (hp : ComputableInPolyTime pairs encIn encDHPSIDoubleBlindedWords)
    (hx : ComputableInPolyTime xs encIn (encList encBits)) :
    ComputableInPolyTime (fun c => dhpsiReplayDoubleBlind (pairs c) (xs c))
      encIn encDHPSIDoubleBlindedWords := by
  unfold dhpsiReplayDoubleBlind
  refine ComputableInPolyTime.mapWithInput hx ?_
  have hid := ComputableInPolyTime.id' (encIn := encProd encIn encBits)
  have hfind : ComputableInPolyTime
      (fun q : γ × List Bool => (pairs q.1).find? fun p => p.inputWord == q.2)
      (encProd encIn encBits) (encSilentOption encDHPSIDoubleBlindedWord) := by
    refine ComputableInPolyTime.findWithInput (hp.comp hid.fst') ?_
    have hq := ComputableInPolyTime.id'
      (encIn := encProd (encProd encIn encBits) encDHPSIDoubleBlindedWord)
    have hin : ComputableInPolyTime (fun q => q.2.inputWord)
        (encProd (encProd encIn encBits) encDHPSIDoubleBlindedWord) encBits := by fun_prop
    exact hin.beq hq.fst'.snd'
  exact ComputableInPolyTime.optionGetDWithInput hfind
    (encDHPSIDoubleBlindedWord_mk_polyTime hid.snd' (ComputableInPolyTime.const []))

private theorem dhpsiReplayDoubleBlind_eq_doubleBlind (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (e : ℕ) (pairs : List DHPSIDoubleBlindedWord) (xs : List (List Bool))
    (hex : ∀ u ∈ dhpsiCanonWords xs, ∃ p ∈ pairs, p.inputWord = u)
    (hcorr : ∀ p ∈ pairs, p.outputWord = dhpsiBlindWord F d e p.inputWord) :
    dhpsiReplayDoubleBlind pairs (dhpsiCanonWords xs) = dhpsiDoubleBlindWords F d e xs := by
  unfold dhpsiReplayDoubleBlind dhpsiDoubleBlindWords
  refine List.map_congr_left fun u hu => ?_
  rcases hex u hu with ⟨p₀, hp₀, hin⟩
  have hne : (pairs.find? fun p => p.inputWord == u).isSome :=
    List.find?_isSome.mpr ⟨p₀, hp₀, beq_iff_eq.mpr hin⟩
  rcases Option.isSome_iff_exists.mp hne with ⟨p, hp⟩
  rw [hp, Option.getD_some]
  have hpmem := List.mem_of_find?_eq_some hp
  have hpeq : p.inputWord = u :=
    beq_iff_eq.mp (List.find?_some (p := fun p : DHPSIDoubleBlindedWord =>
      p.inputWord == u) hp)
  exact DHPSIDoubleBlindedWord.ext hpeq ((hcorr p hpmem).trans (congrArg _ hpeq))

private noncomputable def dhpsiSampleRandElems (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (count : ℕ) : ProbComp (List (List Bool)) :=
  OracleComp.replicate count
    ((fun t => dhpsiBlindWord F d t (F.encode d (F.generator d))) <$> F.sampleExp n d)

private theorem isPPTOn_dhpsiSampleRandElems (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {count : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcnt : ComputableInPolyTime count encIn encUnary) :
    IsPPTOn encIn (encList encBits)
      (fun c => dhpsiSampleRandElems F (n c) (d c) (count c)) := by
  unfold dhpsiSampleRandElems
  have hstep : IsPPTOn encIn encBits fun c =>
      (fun t => dhpsiBlindWord F (d c) t (F.encode (d c) (F.generator (d c)))) <$>
        F.sampleExp (n c) (d c) := by
    refine (F.isPPTOn_sampleExp hn hd).map_with ?_
    have hp := ComputableInPolyTime.id' (encIn := encProd encIn encNat)
    exact computableInPolyTime_dhpsiBlindWord F (hd.comp hp.fst') hp.snd'
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator (hd.comp hp.fst'))
  exact IsPPTOn.replicate hstep hcnt

private theorem advantage_bind_dhpsiSampleRandElems_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (count : ℕ) (k : List (List Bool) → Game) :
    Game.advantage ((ProbComp.eval (dhpsiSampleRandElems F n d count)).bind k)
      ((PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
          fun t : ZMod (F.order d) => F.encode d (t • F.generator d)) count).bind
        fun f => k (List.ofFn f)) ≤ (count : ℝ≥0) / 2 ^ n := by
  have h1 : ProbComp.eval (dhpsiSampleRandElems F n d count) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) count).map fun f =>
        List.ofFn fun i => F.encode d ((f i : ZMod (F.order d)) • F.generator d) := by
    unfold dhpsiSampleRandElems
    rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.map_comp]
    simp only [Function.comp_def, dhpsiBlindWord_encode]
  have h2 : (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun t : ZMod (F.order d) => F.encode d (t • F.generator d)) count).bind
      (fun f => k (List.ofFn f)) =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) count).bind fun f =>
        k (List.ofFn fun i => F.encode d (f i • F.generator d)) := by
    rw [PMF.iid_map, PMF.bind_map]
    rfl
  rw [h1, PMF.bind_map, h2]
  exact F.advantage_bind_iid_sampleExp_le n d count fun f =>
    k (List.ofFn fun i => F.encode d (f i • F.generator d))

/-! ### PPT stateful chronological RO handler for reductions -/

@[ext] private structure DHPSIROEntry where
  isBefore : Bool
  isAt : Bool
  query : List Bool
  elemWord : List Bool
  scalar : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROEntry : DHPSIROEntry where
  isBefore : encBool, isAt : encBool, query : encBits, elemWord : encBits, scalar : encNat

@[ext] private structure DHPSIROCaller (Desc : Type) where
  secParam : ℕ
  groupParameters : Desc
  vWord : List Bool
  idx : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROCaller (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIROCaller Desc where
  secParam : encUnary, groupParameters : encDesc, vWord : encBits, idx : encUnary

private abbrev dhpsiUnitEnc : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private noncomputable def dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool)
    (st : List DHPSIROEntry) : ProbComp (List Bool × List DHPSIROEntry) :=
  let found := st.find? fun e => e.query == request.2
  if found.isSome then
    pure ((found.getD ⟨false, false, [], [], 0⟩).elemWord, st)
  else if decide (st.length = caller.idx) then
    pure (caller.vWord, ⟨false, true, request.2, caller.vWord, 0⟩ :: st)
  else do
    let r ← F.sampleExp caller.secParam caller.groupParameters
    let t := r % F.order caller.groupParameters
    let w := dhpsiBlindWord F caller.groupParameters t
      (F.encode caller.groupParameters (F.generator caller.groupParameters))
    return (w, ⟨decide (st.length < caller.idx), false, request.2, w, t⟩ :: st)

private theorem isPPTOn_dhpsiPPTOracleMiss (F : DecodablePrimeOrderGroupFamily) :
    let encIn := encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
      (encList encDHPSIROEntry)
    IsPPTOn encIn (encProd encBits (encList encDHPSIROEntry)) fun p =>
      if decide (p.2.2.length = p.1.idx) then
        pure (p.1.vWord, ⟨false, true, p.2.1.2, p.1.vWord, 0⟩ :: p.2.2)
      else do
        let r ← F.sampleExp p.1.secParam p.1.groupParameters
        let t := r % F.order p.1.groupParameters
        let w := dhpsiBlindWord F p.1.groupParameters t
          (F.encode p.1.groupParameters (F.generator p.1.groupParameters))
        return (w, ⟨decide (p.2.2.length < p.1.idx), false, p.2.1.2, w, t⟩ :: p.2.2) := by
  let encIn := encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
    (encList encDHPSIROEntry)
  have hcall := ComputableInPolyTime.id' (encIn := encIn)
  have hreq0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.2.1.2) encIn encBits := hcall.snd'.fst'.snd'
  have hst0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.2.2) encIn (encList encDHPSIROEntry) := hcall.snd'.snd'
  have hlen0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.2.2.length) encIn encUnary :=
    ComputableInPolyTime.length_list' hst0
  have hidx0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.1.idx) encIn encUnary :=
    encDHPSIROCaller_idx_polyTime F.Desc F.encDesc hcall.fst'
  have heq0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => decide (p.2.2.length = p.1.idx)) encIn encBool :=
    ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.unary_le.comp (hlen0.prod hidx0)).prod
      (ComputableInPolyTime.unary_le.comp (hidx0.prod hlen0))) |>.of_enc_eq fun q => by
        simp [Nat.eq_iff_le_and_ge]
  have hv0 : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.1.vWord) encIn encBits :=
    encDHPSIROCaller_vWord_polyTime F.Desc F.encDesc hcall.fst'
  have hent0 := encDHPSIROEntry_mk_polyTime (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true) hreq0 hv0 (ComputableInPolyTime.const 0)
  refine IsPPTOn.cond heq0 (hv0.prod (ComputableInPolyTime.cons' hent0 hst0)).isPPTOn ?_
  have hn : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.1.secParam) encIn encUnary :=
    encDHPSIROCaller_secParam_polyTime F.Desc F.encDesc hcall.fst'
  have hd : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.1.groupParameters) encIn F.encDesc :=
    encDHPSIROCaller_groupParameters_polyTime F.Desc F.encDesc hcall.fst'
  refine (F.isPPTOn_sampleExp hn hd).bind_with ?_
  have hp := ComputableInPolyTime.id' (encIn := encProd encIn encNat)
  have hreq : ComputableInPolyTime (fun q => q.1.2.1.2) (encProd encIn encNat) encBits :=
    hp.fst'.snd'.fst'.snd'
  have hst : ComputableInPolyTime (fun q => q.1.2.2) (encProd encIn encNat)
      (encList encDHPSIROEntry) := hp.fst'.snd'.snd'
  have hlen : ComputableInPolyTime (fun q => q.1.2.2.length) (encProd encIn encNat) encUnary :=
    ComputableInPolyTime.length_list' hst
  have hidx : ComputableInPolyTime (fun q => q.1.1.idx) (encProd encIn encNat) encUnary :=
    encDHPSIROCaller_idx_polyTime F.Desc F.encDesc hp.fst'.fst'
  have ht : ComputableInPolyTime (fun q => q.2 % F.order q.1.1.groupParameters)
      (encProd encIn encNat) encNat :=
    hp.snd'.binary_mod' (F.computableInPolyTime_order_comp (hd.comp hp.fst'))
  have hw := computableInPolyTime_dhpsiBlindWord F (hd.comp hp.fst') ht
    (PrimeOrderGroupFamily.computableInPolyTime_encode_generator (hd.comp hp.fst'))
  have hentry := encDHPSIROEntry_mk_polyTime (hlen.unary_lt' hidx)
    (ComputableInPolyTime.const false) hreq hw ht
  exact (hw.prod (hentry.cons' hst)).isPPTOn

private theorem computableInPolyTime_findROEntry {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → List DHPSIROEntry} {q : γ → List Bool}
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun c => (st c).find? fun e => e.query == q c)
      encIn (encSilentOption encDHPSIROEntry) := by
  refine ComputableInPolyTime.findWithInput hst ?_
  have hr := ComputableInPolyTime.id' (encIn := encProd encIn encDHPSIROEntry)
  exact (encDHPSIROEntry_query_polyTime hr.snd').beq (hq.comp hr.fst')

private theorem isPPTOn_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
        (encList encDHPSIROEntry))
      (encProd encBits (encList encDHPSIROEntry))
      (fun ⟨caller, request, st⟩ => dhpsiPPTOracle F caller request st) := by
  let encIn := encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
    (encList encDHPSIROEntry)
  have hcall := ComputableInPolyTime.id' (encIn := encIn)
  have hreq : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.2.1.2) encIn encBits := hcall.snd'.fst'.snd'
  have hst : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => p.2.2) encIn (encList encDHPSIROEntry) := hcall.snd'.snd'
  have hfound := computableInPolyTime_findROEntry hst hreq
  refine IsPPTOn.cond (ComputableInPolyTime.optionIsSome hfound) ?_
    (isPPTOn_dhpsiPPTOracleMiss F)
  have hget : ComputableInPolyTime
      (fun p => (p.2.2.find? fun e => e.query == p.2.1.2).getD ⟨false, false, [], [], 0⟩)
      encIn encDHPSIROEntry :=
    ComputableInPolyTime.optionGetDWithInput hfound (ComputableInPolyTime.const _)
  have helem := encDHPSIROEntry_elemWord_polyTime hget
  exact (helem.prod hst).isPPTOn

private noncomputable def dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (req : List Bool) : ℕ :=
  let b := max caller.vWord.length (dhpsiHashLen F caller.groupParameters) +
    (encNat (F.order caller.groupParameters)).length + req.length
  8 * b + 128

private theorem computableInPolyTime_dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × List Bool =>
        dhpsiPPTOracleResources F p.1 p.2)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary := by
  unfold dhpsiPPTOracleResources
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encDHPSIROCaller F.Desc F.encDesc) encBits)
  have hv : ComputableInPolyTime (fun p => p.1.vWord.length)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (encDHPSIROCaller_vWord_polyTime F.Desc F.encDesc hp.fst')
  have hd : ComputableInPolyTime (fun p => p.1.groupParameters)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) F.encDesc :=
    encDHPSIROCaller_groupParameters_polyTime F.Desc F.encDesc hp.fst'
  have hh := computableInPolyTime_dhpsiHashLen F hd
  have hord : ComputableInPolyTime (fun p => (encNat (F.order p.1.groupParameters)).length)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp (F.computableInPolyTime_order_comp hd)
  have hreq : ComputableInPolyTime (fun p => p.2.length)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp hp.snd'
  have hmax : ComputableInPolyTime
      (fun p => max p.1.vWord.length (dhpsiHashLen F p.1.groupParameters))
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary :=
    ComputableInPolyTime.unary_max.comp (hv.prod hh)
  have hb := (hmax.unary_add' hord).unary_add' hreq
  exact ((ComputableInPolyTime.const (encOut := encUnary) 8).unary_mul' hb).unary_add'
    (ComputableInPolyTime.const (encOut := encUnary) 128)

private theorem length_encDHPSIROEntry_le (e : DHPSIROEntry) :
    (encDHPSIROEntry e).length ≤
      2 * e.query.length + 2 * e.elemWord.length + 2 * (encNat e.scalar).length + 24 := by
  have he : encDHPSIROEntry e =
      encProd encBool (encProd encBool (encProd encBits (encProd encBits encNat)))
        (e.isBefore, e.isAt, e.query, e.elemWord, e.scalar) := encDHPSIROEntry_apply e
  rw [he]
  enc_len

private theorem dhpsiPPTOracle_preserve_cons (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    {b₁ b₂ : Bool} {w : List Bool} {sc : ℕ}
    (hw : w.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (hsc : (encNat sc).length ≤ (encNat (F.order caller.groupParameters)).length) :
    let e : DHPSIROEntry := ⟨b₁, b₂, request.2, w, sc⟩
    (∀ e' ∈ e :: st, e'.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      e.elemWord.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry (e :: st)).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  intro e
  have hlen := length_encDHPSIROEntry_le e
  have hent : e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := hw
  have hcons : (encList encDHPSIROEntry (e :: st)).length =
      2 * (encDHPSIROEntry e).length + 1 + (encList encDHPSIROEntry st).length := by
    rw [encList_cons, List.length_append, length_delimit]
  refine ⟨fun e' he' => ?_, by dsimp [dhpsiPPTOracleResources]; omega,
    by dsimp only [dhpsiPPTOracleResources, e] at hlen hcons ⊢; omega⟩
  rcases List.mem_cons.mp he' with rfl | he'
  · exact hent
  · exact hinv e' he'

private theorem dhpsiPPTOracle_preserve (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (res : List Bool × List DHPSIROEntry)
    (hmem : res ∈ (ProbComp.eval (dhpsiPPTOracle F caller request st)).support) :
    (∀ e ∈ res.2, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      res.1.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry res.2).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  unfold dhpsiPPTOracle at hmem; dsimp only at hmem
  by_cases hfound : (st.find? fun e => e.query == request.2).isSome
  · simp only [hfound, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    rcases Option.isSome_iff_exists.mp hfound with ⟨e, he⟩
    have hlen := hinv e (List.mem_of_find?_eq_some he)
    rw [he, Option.getD_some]
    exact ⟨hinv, by dsimp only [dhpsiPPTOracleResources]; omega, Nat.le_add_right _ _⟩
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hat : st.length = caller.idx
    · simp only [hat, decide_true, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hmem
      subst hmem
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv (le_max_left _ _)
        (length_encNat_mono (Nat.zero_le _))
    · simp only [hat, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.support_bind, Set.mem_iUnion, PMF.support_pure,
        Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨r, _, hres⟩; subst hres
      have hw : (dhpsiBlindWord F caller.groupParameters (r % F.order caller.groupParameters)
          (F.encode caller.groupParameters (F.generator caller.groupParameters))).length ≤
          max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
        rw [dhpsiBlindWord_encode]
        exact (length_encode_le_dhpsiHashLen F caller.groupParameters _).trans (le_max_right _ _)
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv hw
        (length_encNat_mono (Nat.mod_lt r (F.prime_order caller.groupParameters).pos).le)

end Helpers

/-! ### Layer 3: Certified uniform strict oracle-PPT simulators -/

section Simulators

variable (F : DecodablePrimeOrderGroupFamily)

@[fun_prop] private theorem computableInPolyTime_dhpsiFilterHashes {γ : Type}
    {encIn : γ ↪ List Bool} {h : γ → List (List Bool × List Bool)}
    {inter : γ → List (List Bool)}
    (hh : ComputableInPolyTime h encIn encDHPSIHashPairs)
    (hi : ComputableInPolyTime inter encIn (encList encBits)) :
    ComputableInPolyTime
      (fun c => ((h c).filter fun p => decide (p.1 ∈ inter c)).map Prod.snd)
      encIn (encList encBits) := by
  refine (ComputableInPolyTime.map (ComputableInPolyTime.snd encBits encBits)).comp
    (ComputableInPolyTime.filterWithInput hh ?_)
  have hr := ComputableInPolyTime.id' (encIn := encProd encIn (encProd encBits encBits))
  exact ComputableInPolyTime.decide_mem (hi.comp hr.fst') hr.snd'.fst'

private abbrev encDHPSIPeerSimOut :
    (List (List Bool) × ℕ × ℕ × List DHPSIDoubleBlindedWord × List (List Bool)) ↪ List Bool :=
  encProd (encList encBits) (encProd encNat (encProd encNat
    (encProd encDHPSIDoubleBlindedWords (encList encBits))))

/-- Shared corrupted-party simulator core for 2-message client and 3-message server views. -/
private noncomputable def dhpsiPeerSimCore (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit
      (List (List Bool) × ℕ × ℕ × List DHPSIDoubleBlindedWord × List (List Bool)) := do
  let e₁ ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let e₂ ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let S₀ := dhpsiCanonWords x.clientSet
  let inter₀ := dhpsiCanonInter S₀ (dhpsiCanonWords x.intersection)
  let hS ← dhpsiQueryHashes (dhpsiHashLen F x.groupParameters) S₀
  let selfMsg := dhpsiBlindWords F x.groupParameters e₁ (hS.map Prod.snd)
  let echoed := dhpsiDoubleBlindWords F x.groupParameters e₂ selfMsg
  let interHashes := (hS.filter fun p => decide (p.1 ∈ inter₀)).map Prod.snd
  let randElems ← ProbOracleComp.sample
    (dhpsiSampleRandElems F x.secParam x.groupParameters (x.peerCard - inter₀.length))
  let peerMsg := dhpsiCanonWords
    (dhpsiBlindWords F x.groupParameters e₂ interHashes ++ randElems)
  return (S₀, e₁, e₂, echoed, peerMsg)

private theorem isOraclePPTOn_dhpsiPeerSimCore :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIPeerSimOut (dhpsiPeerSimCore F) := by
  unfold dhpsiPeerSimCore
  let encX := encDHPSIClientSimInput F.encDesc
  have h0 := ComputableInPolyTime.id' (encIn := encX)
  have hn := encDHPSIClientSimInput_secParam_polyTime F.encDesc h0
  have hd := encDHPSIClientSimInput_groupParameters_polyTime F.encDesc h0
  refine IsOraclePPTOn.bind_with
      ((F.isPPTOn_sampleNonzeroExp hn hd).isOraclePPTOn (Operation := Unit)) ?_
  let encX1 := encProd encX encNat
  have hp1 := ComputableInPolyTime.id' (encIn := encX1)
  refine IsOraclePPTOn.bind_with
      ((F.isPPTOn_sampleNonzeroExp (hn.comp hp1.fst')
        (hd.comp hp1.fst')).isOraclePPTOn (Operation := Unit)) ?_
  let encX12 := encProd encX1 encNat
  have hp2 := ComputableInPolyTime.id' (encIn := encX12)
  have hd2 := hd.comp hp2.fst'.fst'
  have hS2 := computableInPolyTime_dhpsiCanonWords
    (encDHPSIClientSimInput_clientSet_polyTime F.encDesc hp2.fst'.fst')
  refine IsOraclePPTOn.bind_with
      (isOraclePPTOn_dhpsiQueryHashes (computableInPolyTime_dhpsiHashLen F hd2) hS2) ?_
  let encX12h := encProd encX12 encDHPSIHashPairs
  have hp3 := ComputableInPolyTime.id' (encIn := encX12h)
  have hx3 := hp3.fst'.fst'.fst'
  have hpc := encDHPSIClientSimInput_peerCard_polyTime F.encDesc hx3
  have hcs := encDHPSIClientSimInput_clientSet_polyTime F.encDesc hx3
  have his := encDHPSIClientSimInput_intersection_polyTime F.encDesc hx3
  have hcnt := hpc.unary_sub' (ComputableInPolyTime.length_list'
    (computableInPolyTime_dhpsiCanonInter (computableInPolyTime_dhpsiCanonWords hcs)
      (computableInPolyTime_dhpsiCanonWords his)))
  have hrand : IsOraclePPTOn (Operation := Unit) encX12h (encList encBits) (fun q =>
      ProbOracleComp.sample (dhpsiSampleRandElems F q.1.1.1.secParam q.1.1.1.groupParameters
        (q.1.1.1.peerCard - (dhpsiCanonInter (dhpsiCanonWords q.1.1.1.clientSet)
          (dhpsiCanonWords q.1.1.1.intersection)).length))) :=
    (isPPTOn_dhpsiSampleRandElems F (hn.comp hx3) (hd.comp hx3) hcnt).isOraclePPTOn
  refine IsOraclePPTOn.bind_with hrand ?_
  have hq := ComputableInPolyTime.id' (encIn := encProd encX12h (encList encBits))
  have hx := hq.fst'.fst'.fst'.fst'
  have hd' := encDHPSIClientSimInput_groupParameters_polyTime F.encDesc hx
  have hS := computableInPolyTime_dhpsiCanonWords
    (encDHPSIClientSimInput_clientSet_polyTime F.encDesc hx)
  have hi := computableInPolyTime_dhpsiCanonInter hS
    (computableInPolyTime_dhpsiCanonWords
      (encDHPSIClientSimInput_intersection_polyTime F.encDesc hx))
  have he₁ := hq.fst'.fst'.fst'.snd'
  have he₂ := hq.fst'.fst'.snd'
  have hh := hq.fst'.snd'
  have hmsg := computableInPolyTime_dhpsiBlindWords F hd' he₁
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encBits encBits)).comp hh)
  have hecho := computableInPolyTime_dhpsiDoubleBlindWords F hd' he₂ hmsg
  have hpeer := computableInPolyTime_dhpsiCanonWords
    ((computableInPolyTime_dhpsiBlindWords F hd' he₂
      (computableInPolyTime_dhpsiFilterHashes hh hi)).listAppend' hq.snd')
  exact (hS.prod (he₁.prod (he₂.prod (hecho.prod hpeer)))).isOraclePPTOn

/-- Corrupted-client simulator for 2-message `DH-PSI`. -/
private noncomputable def dhpsiClient2Sim (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit DHPSIClientView2 :=
  (fun (A₀, α, _, echoed, serverBlinded) => ⟨A₀, α, ⟨echoed, serverBlinded⟩⟩) <$>
    dhpsiPeerSimCore F x

private theorem isOraclePPTOn_dhpsiClient2Sim :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView2 (dhpsiClient2Sim F) := by
  refine (isOraclePPTOn_dhpsiPeerSimCore F).map ?_
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIPeerSimOut)
  exact encDHPSIClientView2_mk_polyTime hp.fst' hp.snd'.fst'
    (encDHPSIServerResponseWord_mk_polyTime hp.snd'.snd'.snd'.fst' hp.snd'.snd'.snd'.snd')

/-- Corrupted-client simulator for 3-message `DH-PSI`, obtained deterministically from
`dhpsiClient2Sim`. -/
private noncomputable def dhpsiClient3Sim (x : DHPSIClientSimInput F.Desc) :
    FunctionOracleComp Unit DHPSIClientView3 := do
  let view₂ ← dhpsiClient2Sim F x
  return ⟨view₂.clientSet, view₂.keyExp, view₂.response,
    dhpsiClientRound3Word F x.groupParameters view₂.keyExp view₂.response⟩

private theorem isOraclePPTOn_dhpsiClient3Sim :
    IsOraclePPTOn (encDHPSIClientSimInput F.encDesc) encDHPSIClientView3 (dhpsiClient3Sim F) := by
  refine (isOraclePPTOn_dhpsiClient2Sim F).bind_with ?_
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encDHPSIClientSimInput F.encDesc) encDHPSIClientView2)
  have hd := encDHPSIClientSimInput_groupParameters_polyTime F.encDesc hp.fst'
  have hcs := encDHPSIClientView2_clientSet_polyTime hp.snd'
  have hkey := encDHPSIClientView2_keyExp_polyTime hp.snd'
  have hresp := encDHPSIClientView2_response_polyTime hp.snd'
  exact (encDHPSIClientView3_mk_polyTime hcs hkey hresp
    (computableInPolyTime_dhpsiClientRound3Word F hd hkey hresp)).isOraclePPTOn

/-- Corrupted-server simulator for 2-message `DH-PSI`. -/
private noncomputable def dhpsiServer2Sim (x : DHPSIServerSimInput2 F.Desc) :
    FunctionOracleComp Unit DHPSIServerView2 := do
  let β ← ProbOracleComp.sample (F.sampleNonzeroExp x.secParam x.groupParameters)
  let randElems ← ProbOracleComp.sample
    (dhpsiSampleRandElems F x.secParam x.groupParameters x.peerCard)
  return ⟨dhpsiCanonWords x.serverSet, β, dhpsiCanonWords randElems⟩

private theorem isOraclePPTOn_dhpsiServer2Sim :
    IsOraclePPTOn (encDHPSIServerSimInput2 F.encDesc) encDHPSIServerView2 (dhpsiServer2Sim F) := by
  unfold dhpsiServer2Sim
  let encX := encDHPSIServerSimInput2 F.encDesc
  have h0 := ComputableInPolyTime.id' (encIn := encX)
  have hn := encDHPSIServerSimInput2_secParam_polyTime F.encDesc h0
  have hd := encDHPSIServerSimInput2_groupParameters_polyTime F.encDesc h0
  have hcnt := encDHPSIServerSimInput2_peerCard_polyTime F.encDesc h0
  refine IsOraclePPTOn.bind_with
      ((F.isPPTOn_sampleNonzeroExp hn hd).isOraclePPTOn (Operation := Unit)) ?_
  have hp := ComputableInPolyTime.id' (encIn := encProd encX encNat)
  have hrand : IsOraclePPTOn (Operation := Unit) (encProd encX encNat) (encList encBits) (fun p =>
      ProbOracleComp.sample
        (dhpsiSampleRandElems F p.1.secParam p.1.groupParameters p.1.peerCard)) :=
    (isPPTOn_dhpsiSampleRandElems F (hn.comp hp.fst') (hd.comp hp.fst')
      (hcnt.comp hp.fst')).isOraclePPTOn
  refine IsOraclePPTOn.bind_with hrand ?_
  have hq := ComputableInPolyTime.id' (encIn := encProd (encProd encX encNat) (encList encBits))
  have hbs := computableInPolyTime_dhpsiCanonWords
    (encDHPSIServerSimInput2_serverSet_polyTime F.encDesc hq.fst'.fst')
  exact (encDHPSIServerView2_mk_polyTime hbs hq.fst'.snd'
    (computableInPolyTime_dhpsiCanonWords hq.snd')).isOraclePPTOn

/-- Corrupted-server simulator for 3-message `DH-PSI`, reusing `dhpsiPeerSimCore`. -/
private noncomputable def dhpsiServer3Sim (x : DHPSIServerSimInput3 F.Desc) :
    FunctionOracleComp Unit DHPSIServerView3 :=
  (fun (B₀, β, _, echoed₂, msg₁) => ⟨B₀, β, msg₁, echoed₂⟩) <$>
    dhpsiPeerSimCore F ⟨x.secParam, x.groupParameters, x.serverSet, x.intersection, x.peerCard⟩

private theorem isOraclePPTOn_dhpsiServer3Sim :
    IsOraclePPTOn (encDHPSIServerSimInput3 F.encDesc) encDHPSIServerView3 (dhpsiServer3Sim F) := by
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIServerSimInput3 F.encDesc)
  have hprep : ComputableInPolyTime
      (fun x : DHPSIServerSimInput3 F.Desc =>
        (⟨x.secParam, x.groupParameters, x.serverSet, x.intersection, x.peerCard⟩ :
          DHPSIClientSimInput F.Desc))
      (encDHPSIServerSimInput3 F.encDesc) (encDHPSIClientSimInput F.encDesc) :=
    encDHPSIClientSimInput_mk_polyTime F.encDesc
      (encDHPSIServerSimInput3_secParam_polyTime F.encDesc hp)
      (encDHPSIServerSimInput3_groupParameters_polyTime F.encDesc hp)
      (encDHPSIServerSimInput3_serverSet_polyTime F.encDesc hp)
      (encDHPSIServerSimInput3_intersection_polyTime F.encDesc hp)
      (encDHPSIServerSimInput3_peerCard_polyTime F.encDesc hp)
  refine ((isOraclePPTOn_dhpsiPeerSimCore F).preprocess hprep).map ?_
  have hq := ComputableInPolyTime.id' (encIn := encDHPSIPeerSimOut)
  exact encDHPSIServerView3_mk_polyTime hq.fst' hq.snd'.fst'
    hq.snd'.snd'.snd'.snd' hq.snd'.snd'.snd'.fst'

end Simulators

/-! ### Layer 4: Shared DDH chronological hybrid core and asymptotic theorems -/

section HybridCore

open scoped Cslib.Probability.PMF

private theorem dhpsiQueryHashes_isQueryBounded (limit : ℕ) (xs : List (List Bool)) :
    (dhpsiQueryHashes limit xs).IsQueryBounded (dhpsiCanonWords xs).length := by
  unfold dhpsiQueryHashes
  suffices h : ∀ ls : List (List Bool),
    (ls.mapM fun x => (x, ·) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), x))).IsQueryBounded
      ls.length from h (dhpsiCanonWords xs)
  intro ls
  induction ls with
  | nil => simpa using IsCostBounded.pure ([] : List (List Bool × List Bool)) 0
  | cons x ls ih =>
    rw [List.mapM_cons, List.length_cons, Nat.add_comm]
    have hx : ProbOracleComp.IsQueryBounded ((x, ·) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))) 1 := by
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
      simpa [ProbOracleComp.query] using
        IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr ((), x))
    refine hx.bind fun _ => ?_
    rw [← Nat.add_zero ls.length]
    exact ih.bind fun _ => IsCostBounded.pure _ 0

private theorem advantage_bind_sampleModNat_fin_le (n M : ℕ) [NeZero M] (k : Fin M → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind fun r =>
        k ⟨r % M, Nat.mod_lt r (NeZero.pos M)⟩)
      ((PMF.uniformOfFintype (Fin M)).bind k) ≤ 1 / 2 ^ n := by
  have hcast : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)).bind (fun x : ZMod M => k ⟨x.val, ZMod.val_lt x⟩) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind fun r =>
        k ⟨r % M, Nat.mod_lt r (NeZero.pos M)⟩ := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    simp [ZMod.val_natCast]
  let e : ZMod M ≃ Fin M :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun x => x.val
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  have hu : (PMF.uniformOfFintype (ZMod M)).bind (fun x : ZMod M => k ⟨x.val, ZMod.val_lt x⟩) =
      (PMF.uniformOfFintype (Fin M)).bind k := by
    change (PMF.uniformOfFintype (ZMod M)).bind (k ∘ e) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_equiv e]
  have hord_le : (M : ℝ) ≤ 2 ^ (encNat M).length := by
    exact_mod_cast (by simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
      (Nat.lt_size_self M).le)
  have hdiv : (M : ℝ) / 2 ^ (encNat M).length ≤ 1 := (div_le_one (by positivity)).mpr hord_le
  have hdist : dist ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)) (PMF.uniformOfFintype (ZMod M)) ≤ 1 / 2 ^ n := by
    refine (ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans ?_
    calc
      (M : ℝ) / 2 ^ (n + (encNat M).length)
          = ((M : ℝ) / 2 ^ (encNat M).length) / 2 ^ n := by rw [pow_add]; ring
      _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hdiv (by positivity)
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist, ← hcast, ← hu]
  exact (PMF.dist_bind_le _ _ _).trans (hdist.trans_eq (by simp))

private noncomputable def dhpsiExactOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (vWord : List Bool) (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  let found := st.find? fun e => e.query == req.2
  if found.isSome then
    PMF.pure ((found.getD ⟨false, false, [], [], 0⟩).elemWord, st)
  else if decide (st.length = idx) then
    PMF.pure (vWord, ⟨false, true, req.2, vWord, 0⟩ :: st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), false, req.2, w, t.val⟩ :: st)

private noncomputable def dhpsiUnifiedOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  let found := st.find? fun e => e.query == req.2
  if found.isSome then
    PMF.pure ((found.getD ⟨false, false, [], [], 0⟩).elemWord, st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), decide (st.length = idx), req.2, w, t.val⟩ :: st)

private def dhpsiEraseEntries (st : List DHPSIROEntry) : List ((Unit × List Bool) × List Bool) :=
  st.map fun e => (((), e.query), e.elemWord)

private theorem lookup_dhpsiEraseEntries (st : List DHPSIROEntry) (q : List Bool) :
    (dhpsiEraseEntries st).lookup ((), q) = (st.find? fun e => e.query == q).map
      DHPSIROEntry.elemWord := by
  rw [dhpsiEraseEntries, List.lookup_eq_map_find?, List.find?_map, Option.map_map]
  rw [show ((fun e : (Unit × List Bool) × List Bool => ((), q) == e.1) ∘
        fun e : DHPSIROEntry => (((), e.query), e.elemWord)) = fun e => e.query == q from
      funext fun e => Bool.eq_iff_iff.mpr (by
        rw [Function.comp_apply, beq_iff_eq, beq_iff_eq, Prod.mk.injEq]
        exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩)]
  rfl

private theorem runWith_dhpsiUnifiedOracle_to_ro (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).map
        (fun z => (z.1, dhpsiEraseEntries z.2)) =
      ProbOracleComp.runWith (dhpsiROOracle F d) p (dhpsiEraseEntries st) := by
  refine ProbOracleComp.runWith_map_state (dhpsiUnifiedOracle F d idx) (dhpsiROOracle F d)
    dhpsiEraseEntries ?_ p st
  intro ⟨u, q⟩ s
  cases u
  simp only [dhpsiUnifiedOracle, dhpsiROOracle, memoize]
  rw [lookup_dhpsiEraseEntries]
  rcases h : s.find? fun e => e.query == q with _ | e
  · simp [h, PMF.map, PMF.bind_bind, PMF.pure_bind, dhpsiEraseEntries]
  · simp [h]

private def dhpsiEntryIdxInv (idx : ℕ) (st : List DHPSIROEntry) : Prop :=
  (st.map DHPSIROEntry.query).Nodup ∧
  ∀ i (hi : i < st.length),
    st[i].isAt = decide (st.length - 1 - i = idx) ∧
    st[i].isBefore = decide (st.length - 1 - i < idx)

private theorem dhpsiEntryIdxInv_cons {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {q w : List Bool} {s : ℕ}
    (hn : q ∉ st.map DHPSIROEntry.query) :
    dhpsiEntryIdxInv idx (⟨decide (st.length < idx), decide (st.length = idx), q, w, s⟩ :: st) := by
  refine ⟨by simp [hn, hinv.1], fun i hi => ?_⟩
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < st.length := by simpa using hi
    have hstep := hinv.2 j hj
    have heq : st.length - (j + 1) = st.length - 1 - j := by omega
    simpa only [List.getElem_cons_succ, List.length_cons, Nat.add_sub_cancel, heq] using hstep

private def dhpsiMaskAt (e : DHPSIROEntry) : DHPSIROEntry :=
  if e.isAt then { e with scalar := 0 } else e

private noncomputable def dhpsiRelate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : PMF (ZMod (F.order d) × List DHPSIROEntry) :=
  match st.find? (·.isAt) with
  | some e => PMF.pure ((e.scalar : ZMod (F.order d)), st.map dhpsiMaskAt)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun b => (b, st)

private theorem dhpsiEntryIdxInv_find?_isAt_none_iff {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) : (st.find? (·.isAt)).isNone ↔ st.length ≤ idx := by
  rw [Option.isNone_iff_eq_none, List.find?_eq_none]
  constructor
  · intro h
    by_contra hlt
    have hlt' : idx < st.length := Nat.lt_of_not_le hlt
    let i := st.length - 1 - idx
    have hi : i < st.length := by omega
    have hpos : st.length - 1 - i = idx := by omega
    have hat : st[i].isAt = true := by rw [(hinv.2 i hi).1, hpos]; simp
    simpa [hat] using h st[i] (List.getElem_mem hi)
  · intro hle e he
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    have hf : st[i].isAt = false := by
      rw [(hinv.2 i hi).1]; exact decide_eq_false (by omega)
    simp [hf]

private theorem dhpsiEntryIdxInv_map_maskAt_eq {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) (hlen : st.length ≤ idx) :
    st.map dhpsiMaskAt = st := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map]
  have hf : st[i].isAt = false := by
    rw [(hinv.2 i (by simpa using hi)).1]; exact decide_eq_false (by omega)
  simp [dhpsiMaskAt, hf]

private theorem find?_map_dhpsiMaskAt (st : List DHPSIROEntry) (q : List Bool) :
    (st.map dhpsiMaskAt).find? (fun e => e.query == q) =
      (st.find? fun e => e.query == q).map dhpsiMaskAt := by
  rw [List.find?_map]
  refine congrArg (fun p => (st.find? p).map dhpsiMaskAt) (funext fun e => ?_)
  cases h : e.isAt <;> simp [dhpsiMaskAt, h]

private theorem dhpsiEntryIdxInv_maskAt_isSome {st : List DHPSIROEntry} (q : List Bool) :
    ((st.map dhpsiMaskAt).find? fun e => e.query == q).isSome =
      (st.find? fun e => e.query == q).isSome := by
  rw [find?_map_dhpsiMaskAt, Option.isSome_map]

private theorem dhpsiEntryIdxInv_maskAt_elemWord (st : List DHPSIROEntry) (q : List Bool) :
    (((st.map dhpsiMaskAt).find? fun e => e.query == q).getD
      ⟨false, false, [], [], 0⟩).elemWord =
      ((st.find? fun e => e.query == q).getD ⟨false, false, [], [], 0⟩).elemWord := by
  rw [find?_map_dhpsiMaskAt]
  cases st.find? fun e => e.query == q with
  | none => rfl
  | some e => cases h : e.isAt <;> simp [dhpsiMaskAt, h]

private theorem runWith_dhpsiExactOracle_prod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (b : ZMod (F.order d))
    (s : List DHPSIROEntry) :
    ProbOracleComp.runWith (fun q (s' : ZMod (F.order d) × List DHPSIROEntry) =>
        (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
          fun z => (z.1, (s'.1, z.2))) p (b, s) =
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx) p
        s).map fun (a, st) => (a, (b, st)) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | query_bind op cont ih =>
    rw [show PFunctor.FreeM.bind (OracleComp.query op) cont =
      (OracleComp.query op >>= cont) from rfl]
    cases op with
    | inl m =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_apply]
      exact congrArg (PMF.bind _) (funext fun x => ih x s)
    | inr q =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun z => ih z.1 z.2)

private theorem runWith_dhpsiUnifiedOracle_step (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (s : List DHPSIROEntry)
    (hs : dhpsiEntryIdxInv idx s) :
    ((dhpsiUnifiedOracle F d idx req s).bind fun (a, s') =>
        (dhpsiRelate F d s').map (a, ·)) =
      (dhpsiRelate F d s).bind fun st' =>
        (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx req st'.2).map
          fun z => (z.1, (st'.1, z.2)) := by
  dsimp only [dhpsiUnifiedOracle, dhpsiRelate]
  by_cases hf : (s.find? fun e => e.query == req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.pure_bind]
    rcases hfind : s.find? (·.isAt) with _ | e <;> rw [hfind]
    · simp only [dhpsiExactOracle, hf, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
    · simp only [dhpsiExactOracle, dhpsiEntryIdxInv_maskAt_isSome,
        dhpsiEntryIdxInv_maskAt_elemWord, hf, ↓reduceIte, PMF.map, PMF.pure_bind,
        Function.comp_def]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
    rcases hfind : s.find? (·.isAt) with _ | e
    · have hle : s.length ≤ idx :=
        (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mp (by simp [hfind])
      by_cases hat : s.length = idx
      · have hmask : s.map dhpsiMaskAt = s := dhpsiEntryIdxInv_map_maskAt_eq hs hle
        rw [hfind]
        simp only [hat, decide_true, decide_false, lt_irrefl, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, dhpsiMaskAt, List.map_cons, hmask, ZMod.natCast_zmod_val, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def, dhpsiExactOracle, hf]
      · have hlt : s.length < idx := Nat.lt_of_le_of_ne hle hat
        rw [hfind]
        simp only [hat, decide_false, hlt, decide_true, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, hfind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dhpsiExactOracle, hf]
        rw [PMF.bind_comm]
    · have hlt_f : ¬ s.length ≤ idx := fun hle => by
        have := (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mpr hle
        simp [hfind] at this
      have hne : s.length ≠ idx := by omega
      have hlt : ¬ s.length < idx := by omega
      rw [hfind]
      simp only [hne, decide_false, hlt, List.find?_cons, Bool.false_eq_true, ↓reduceIte, hfind,
        List.map_cons, dhpsiMaskAt, List.length_map, dhpsiExactOracle,
        dhpsiEntryIdxInv_maskAt_isSome, hf, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]

private theorem dhpsiUnifiedOracle_entryIdxInv_step (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) :
    ∀ (req : Unit × List Bool) (s : List DHPSIROEntry), dhpsiEntryIdxInv idx s →
      ∀ (a : List Bool) (s' : List DHPSIROEntry),
        (a, s') ∈ (dhpsiUnifiedOracle F d idx req s).support → dhpsiEntryIdxInv idx s' := by
  intro ⟨_, q⟩ s hs a s' hm
  simp only [dhpsiUnifiedOracle] at hm
  by_cases hf : (s.find? fun e => e.query == q).isSome
  · simp only [hf, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨-, rfl⟩; exact hs
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image,
      PMF.mem_support_uniformOfFintype, true_and, Prod.mk.injEq] at hm
    rcases hm with ⟨t, -, rfl, rfl⟩
    have hq : q ∉ s.map DHPSIROEntry.query := fun hm' => by
      rcases List.mem_map.mp hm' with ⟨e, he, rfl⟩
      exact hf (List.find?_isSome.mpr ⟨e, he, beq_self_eq_true _⟩)
    exact dhpsiEntryIdxInv_cons hs hq

private theorem runWith_dhpsiUnifiedOracle_to_exact (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p []).bind fun (a, st) =>
        (dhpsiRelate F d st).map (a, ·)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx) p
          []).map fun (a, st) => (a, (b, st)) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (dhpsiUnifiedOracle F d idx)
    (fun q s' => (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
      fun z => (z.1, (s'.1, z.2)))
    (dhpsiRelate F d) (dhpsiEntryIdxInv idx) (dhpsiUnifiedOracle_entryIdxInv_step F d idx)
    (runWith_dhpsiUnifiedOracle_step F d idx) p [] ⟨by simp, fun _ hi => by cases hi⟩
  refine hsim.trans ?_
  simp only [dhpsiRelate, List.find?_nil, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  exact runWith_dhpsiExactOracle_prod F d idx p b []

private theorem advantage_runState_dhpsiPPTOracle_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (vWord : List Bool) (idx : ℕ) {α : Type}
    (p : FunctionOracleComp Unit α) {q : ℕ} (hq : p.IsQueryBounded q)
    (st : List DHPSIROEntry) (k : α × List DHPSIROEntry → Game) :
    Game.advantage
      ((ProbComp.eval ((p.runState (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩)).run st)).bind k)
      ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx) p st).bind k) ≤
      (q : ℝ≥0) / 2 ^ n := by
  rw [ProbOracleComp.eval_runState]
  induction hq generalizing st with
  | pure a q => simp [ProbOracleComp.runWith_pure]
  | liftBind op cont q _ ih =>
    cases op with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero, ProbOracleComp.runWith, OracleComp.runWith_bind,
        OracleComp.runWith_query, OracleComp.sumHandler, PMF.bind_bind, PMF.bind_map,
        Function.comp_apply]
      exact Game.advantage_bind_le_nnreal _ _ _ fun x => ih x st
    | inr r =>
      simp only [Sum.elim_inr]
      change Game.advantage
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k)
        ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k) ≤
        ((q + 1 : ℕ) : ℝ≥0) / 2 ^ n
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.bind_bind]
      dsimp only [dhpsiPPTOracle, dhpsiExactOracle]
      by_cases hf : (st.find? fun e => e.query == r.2).isSome
      · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        exact (ih _ st).trans (Nat.le_succ q |> fun h => by gcongr)
      · by_cases hat : st.length = idx
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true,
            ProbComp.eval_pure, PMF.pure_bind]
          exact (ih _ _).trans (Nat.le_succ q |> fun h => by gcongr)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.bind_map]
          have hmid := F.advantage_bind_sampleExp_le n d fun t =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
              (cont (F.encode d (t • F.generator d)))
              (⟨decide (st.length < idx), false, r.2, F.encode d (t • F.generator d), t.val⟩ ::
                st)).bind k
          have hfirst : Game.advantage
              ((ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
                (ProbOracleComp.runWith (fun q s => ProbComp.eval
                  (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
                  (cont (dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d))))
                  (⟨decide (st.length < idx), false, r.2,
                    dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)),
                    r₀ % F.order d⟩ :: st)).bind k)
              ((ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
                (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
                  (cont (F.encode d ((r₀ : ZMod (F.order d)) • F.generator d)))
                  (⟨decide (st.length < idx), false, r.2,
                    F.encode d ((r₀ : ZMod (F.order d)) • F.generator d),
                    (r₀ : ZMod (F.order d)).val⟩ :: st)).bind k) ≤
              (q : ℝ≥0) / 2 ^ n := by
            refine Game.advantage_bind_le_nnreal _ _ _ fun r₀ => ?_
            have hblind : dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)) =
                F.encode d ((r₀ : ZMod (F.order d)) • F.generator d) := by
              rw [dhpsiBlindWord_encode, ZMod.natCast_mod]
            simpa only [hblind, ZMod.val_natCast] using ih _ _
          refine (Game.advantage_triangle _ _ _).trans ((add_le_add hfirst hmid).trans_eq ?_)
          rw [← add_div, ← Nat.cast_add_one]

private def dhpsiQueryRank (st : List ((Unit × List Bool) × List Bool)) (q : List Bool) : ℕ :=
  st.reverse.findIdx fun p => p.1.2 == q

private theorem dhpsiQueryRank_eraseEntries_getElem {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {i : ℕ} (hi : i < st.length) :
    dhpsiQueryRank (dhpsiEraseEntries st) st[i].query = st.length - 1 - i := by
  unfold dhpsiQueryRank dhpsiEraseEntries
  have hlen : (st.map fun e => (((), e.query), e.elemWord)).length = st.length := by simp
  have hr : st.length - 1 - i <
      (st.map fun e => (((), e.query), e.elemWord)).reverse.length := by
    rw [List.length_reverse, hlen]; omega
  refine (List.findIdx_eq hr).mpr ⟨?_, fun j hj => ?_⟩
  · simp only [List.getElem_reverse, hlen, List.getElem_map]
    have heq : st.length - 1 - (st.length - 1 - i) = i := by omega
    simp [heq]
  · simp only [List.getElem_reverse, hlen, List.getElem_map]
    refine beq_false_of_ne fun hq => ?_
    have hidx : st.length - 1 - j < st.length := by omega
    have hqm : (st.map DHPSIROEntry.query)[st.length - 1 - j]'(by simp [hidx]) =
        (st.map DHPSIROEntry.query)[i]'(by simp [hi]) := by
      simp only [List.getElem_map]
      exact hq
    have hinj := (hinv.1.getElem_inj_iff (i := st.length - 1 - j) (j := i)).mp hqm
    omega

private theorem dhpsiEntryIdxInv_find?_query_getElem {st : List DHPSIROEntry}
    {q : List Bool} (hq : q ∈ st.map DHPSIROEntry.query) :
    ∃ (i : ℕ) (hi : i < st.length),
      st.find? (fun e => e.query == q) = some st[i] ∧ st[i].query = q := by
  rcases List.mem_map.mp hq with ⟨e₀, he₀, rfl⟩
  have hsome : (st.find? fun e => e.query == e₀.query).isSome :=
    List.find?_isSome.mpr ⟨e₀, he₀, beq_self_eq_true _⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨e, he⟩
  rcases List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he) with ⟨i, hi, rfl⟩
  exact ⟨i, hi, he, beq_iff_eq.mp (List.find?_some (p := fun e : DHPSIROEntry =>
    e.query == e₀.query) he)⟩

private abbrev encDHPSIKeepEntries :
    List (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits (encProd encBits (encProd encBits encBits)))

private def dhpsiBuildKeepEntries (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool)) (st : List DHPSIROEntry) :
    List (List Bool × List Bool × List Bool × List Bool) :=
  xs.map fun q =>
    let e := (st.find? fun e => e.query == q).getD ⟨false, false, q, [], 0⟩
    (q, e.elemWord, dhpsiBlindWord F d e.scalar uWord,
      dhpsiBlindWord F d (localExp * e.scalar) uWord)

private theorem computableInPolyTime_dhpsiBuildKeepEntries (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {uWord : γ → List Bool} {localExp : γ → ℕ}
    {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hl : ComputableInPolyTime localExp encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime
      (fun c => dhpsiBuildKeepEntries F (d c) (uWord c) (localExp c) (xs c) (st c))
      encIn encDHPSIKeepEntries := by
  unfold dhpsiBuildKeepEntries
  refine ComputableInPolyTime.mapWithInput hxs ?_
  have hid := ComputableInPolyTime.id' (encIn := encProd encIn encBits)
  have hfind := computableInPolyTime_findROEntry (hst.comp hid.fst') hid.snd'
  have he : ComputableInPolyTime
      (fun p : γ × List Bool =>
        ((st p.1).find? fun e => e.query == p.2).getD ⟨false, false, p.2, [], 0⟩)
      (encProd encIn encBits) encDHPSIROEntry :=
    ComputableInPolyTime.optionGetDWithInput hfind
      (encDHPSIROEntry_mk_polyTime (ComputableInPolyTime.const false)
        (ComputableInPolyTime.const false) hid.snd' (ComputableInPolyTime.const [])
        (ComputableInPolyTime.const 0))
  have hd' := hd.comp hid.fst'
  have hu' := hu.comp hid.fst'
  have hl' := hl.comp hid.fst'
  have hsc := encDHPSIROEntry_scalar_polyTime he
  have hw₁ := computableInPolyTime_dhpsiBlindWord F hd' hsc hu'
  have hw₂ := computableInPolyTime_dhpsiBlindWord F hd' (hl'.binary_mul' hsc) hu'
  exact hid.snd'.prod ((encDHPSIROEntry_elemWord_polyTime he).prod (hw₁.prod hw₂))

private def dhpsiHasAtInKeep (xs : List (List Bool)) (st : List DHPSIROEntry) : Bool :=
  xs.any fun q => ((st.find? fun e => e.query == q).getD ⟨false, false, [], [], 0⟩).isAt

private theorem computableInPolyTime_dhpsiHasAtInKeep {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiHasAtInKeep (xs c) (st c)) encIn encBool := by
  unfold dhpsiHasAtInKeep
  refine ComputableInPolyTime.anyWithInput hxs ?_
  have hid := ComputableInPolyTime.id' (encIn := encProd encIn encBits)
  have hfind := computableInPolyTime_findROEntry (hst.comp hid.fst') hid.snd'
  have he := ComputableInPolyTime.optionGetDWithInput hfind
    (ComputableInPolyTime.const (⟨false, false, [], [], 0⟩ : DHPSIROEntry))
  exact encDHPSIROEntry_isAt_polyTime he

private noncomputable def dhpsiPPTOracleInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) : Bool :=
  st.all fun e =>
    decide (e.elemWord.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))

private theorem dhpsiPPTOracleInv_iff (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) :
    dhpsiPPTOracleInv F caller st = true ↔
      ∀ e ∈ st, e.elemWord.length ≤
        max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
  simp [dhpsiPPTOracleInv, List.all_eq_true]

private theorem computableInPolyTime_dhpsiPPTOracleInv (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {caller : γ → DHPSIROCaller F.Desc} {st : γ → List DHPSIROEntry}
    (hc : ComputableInPolyTime caller encIn (encDHPSIROCaller F.Desc F.encDesc))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiPPTOracleInv F (caller c) (st c)) encIn encBool := by
  unfold dhpsiPPTOracleInv
  refine ComputableInPolyTime.allWith
    (test := fun p : DHPSIROCaller F.Desc × DHPSIROEntry =>
      decide (p.2.elemWord.length ≤
        max p.1.vWord.length (dhpsiHashLen F p.1.groupParameters))) ?_ hc hst
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encDHPSIROCaller F.Desc F.encDesc) encDHPSIROEntry)
  have helem := ComputableInPolyTime.length_bits.comp (encDHPSIROEntry_elemWord_polyTime hp.snd')
  have hv := ComputableInPolyTime.length_bits.comp
    (encDHPSIROCaller_vWord_polyTime F.Desc F.encDesc hp.fst')
  have hh := computableInPolyTime_dhpsiHashLen F
    (encDHPSIROCaller_groupParameters_polyTime F.Desc F.encDesc hp.fst')
  exact ComputableInPolyTime.unary_le.comp
    (helem.prod (ComputableInPolyTime.unary_max.comp (hv.prod hh)))

private theorem isPPTOn_runState_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    {Caller α β : Type} {encC : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encA encB prog)
    {toCaller : Caller → DHPSIROCaller F.Desc} {prep : Caller → α}
    {init : Caller → List DHPSIROEntry}
    (htc : ComputableInPolyTime toCaller encC (encDHPSIROCaller F.Desc F.encDesc))
    (hprep : ComputableInPolyTime prep encC encA)
    (hinit : ComputableInPolyTime init encC (encList encDHPSIROEntry))
    (hinv : ∀ c, dhpsiPPTOracleInv F (toCaller c) (init c) = true) :
    IsPPTOn encC (encProd encB (encList encDHPSIROEntry))
      (fun c => ((prog (prep c)).runState (dhpsiPPTOracle F (toCaller c))).run (init c)) := by
  refine IsOraclePPTOn.isPPTOn_runState (source := encA) (output := encB)
    (operationEncoding := dhpsiUnitEnc)
    (oracle := fun c req st => dhpsiPPTOracle F (toCaller c) req st)
    (resources := fun c req => dhpsiPPTOracleResources F (toCaller c) req)
    (invariant := fun c st => dhpsiPPTOracleInv F (toCaller c) st = true)
    hprog hprep ?_ hinit hinv ?_ ?_
  · have hp := ComputableInPolyTime.id'
      (encIn := encHandlerCall encC dhpsiUnitEnc (encList encDHPSIROEntry))
    have hin : ComputableInPolyTime
        (fun p : Caller × (Unit × List Bool) × List DHPSIROEntry =>
          (toCaller p.1, p.2.1, p.2.2))
        (encHandlerCall encC dhpsiUnitEnc (encList encDHPSIROEntry))
        (encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
          (encList encDHPSIROEntry)) :=
      (htc.comp hp.fst').prod hp.snd'
    exact (isPPTOn_dhpsiPPTOracle F).preprocess hin
  · have hp := ComputableInPolyTime.id' (encIn := encProd encC encBits)
    exact (computableInPolyTime_dhpsiPPTOracleResources F).comp ((htc.comp hp.fst').prod hp.snd')
  · intro c req st hs res hmem
    have hres := dhpsiPPTOracle_preserve F (toCaller c) req st
      ((dhpsiPPTOracleInv_iff F (toCaller c) st).mp hs) res hmem
    exact ⟨(dhpsiPPTOracleInv_iff F (toCaller c) res.2).mpr hres.1, hres.2.1, hres.2.2⟩

private noncomputable def dhpsiBuildRandWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (uWord wWord : List Bool) (st : List DHPSIROEntry)
    (y : List Bool) : ProbComp (List Bool) :=
  let found := st.find? fun e => e.query == y
  if found.isSome then
    let e := found.getD ⟨false, false, [], [], 0⟩
    if e.isBefore then pure (dhpsiBlindWord F d e.scalar uWord)
    else if e.isAt then pure wWord
    else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d
  else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d

private theorem isPPTOn_dhpsiBuildRandWords (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {uWord wWord : γ → List Bool}
    {st : γ → List DHPSIROEntry} {xs : γ → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hw : ComputableInPolyTime wWord encIn encBits)
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    IsPPTOn encIn (encList encBits)
      (fun c => (xs c).mapM (dhpsiBuildRandWord F (n c) (d c) (uWord c) (wWord c) (st c))) := by
  refine IsPPTOn.mapMWith (element := encBits) (output := encBits) ?_ hxs
  unfold dhpsiBuildRandWord
  have hid := ComputableInPolyTime.id' (encIn := encProd encIn encBits)
  have hn' := hn.comp hid.fst'
  have hd' := hd.comp hid.fst'
  have hu' := hu.comp hid.fst'
  have hw' := hw.comp hid.fst'
  have hst' := hst.comp hid.fst'
  have hfound := computableInPolyTime_findROEntry hst' hid.snd'
  have he := ComputableInPolyTime.optionGetDWithInput hfound
    (ComputableInPolyTime.const (⟨false, false, [], [], 0⟩ : DHPSIROEntry))
  have hsamp : IsPPTOn (encProd encIn encBits) encBits (fun p =>
      (fun r => dhpsiBlindWord F (d p.1) r (F.encode (d p.1) (F.generator (d p.1)))) <$>
        F.sampleExp (n p.1) (d p.1)) := by
    refine (F.isPPTOn_sampleExp hn' hd').map_with ?_
    have hq := ComputableInPolyTime.id' (encIn := encProd (encProd encIn encBits) encNat)
    exact computableInPolyTime_dhpsiBlindWord F (hd'.comp hq.fst') hq.snd'
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator (hd'.comp hq.fst'))
  refine IsPPTOn.cond (ComputableInPolyTime.optionIsSome hfound) ?_ hsamp
  refine IsPPTOn.cond (encDHPSIROEntry_isBefore_polyTime he) ?_ ?_
  · exact (computableInPolyTime_dhpsiBlindWord F hd'
      (encDHPSIROEntry_scalar_polyTime he) hu').isPPTOn
  · exact IsPPTOn.cond (encDHPSIROEntry_isAt_polyTime he) hw'.isPPTOn hsamp

@[ext] private structure DHPSIBuildInput (Desc : Type) where
  secParam : ℕ
  groupParameters : Desc
  choice : DHPSIChoice
  localExp : ℕ
  keepEntries : List (List Bool × List Bool × List Bool × List Bool)
  randWords : List (List Bool)
  deriving DecidableEq

private enc_structure encDHPSIBuildInput (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIBuildInput Desc where
  secParam : encUnary, groupParameters : encDesc, choice : encDHPSIChoice, localExp : encNat,
  keepEntries : encDHPSIKeepEntries, randWords : (encList encBits)

@[ext] private structure DHPSIDDHArgs (Desc : Type) where
  secParam : ℕ
  groupParameters : Desc
  uWord : List Bool
  vWord : List Bool
  wWord : List Bool
  idx : ℕ
  choice : DHPSIChoice
  localExp : ℕ
  st1 : List DHPSIROEntry
  deriving DecidableEq

private enc_structure encDHPSIDDHArgs (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIDDHArgs Desc where
  secParam : encUnary, groupParameters : encDesc, uWord : encBits, vWord : encBits,
  wWord : encBits, idx : encUnary, choice : encDHPSIChoice, localExp : encNat,
  st1 : (encList encDHPSIROEntry)

private structure DHPSIHybridSpec (F : DecodablePrimeOrderGroupFamily) (V : Type) where
  encV : V ↪ List Bool
  env : DHPSIEnvironment F.Desc V
  henv : env.IsPPT F.encDesc encV
  keepQueries : DHPSIChoice → List (List Bool)
  hkeep_poly : ComputableInPolyTime keepQueries encDHPSIChoice (encList encBits)
  hkeep_len : ∀ c, (keepQueries c).length ≤ (encDHPSIChoice c).length
  hkeep_canon : ∀ c, dhpsiCanonWords (keepQueries c) = keepQueries c
  randQueries : DHPSIChoice → List (List Bool)
  hrand_poly : ComputableInPolyTime randQueries encDHPSIChoice (encList encBits)
  hrand_len : ∀ c, (randQueries c).length ≤ (encDHPSIChoice c).length
  hrand_canon : ∀ c, dhpsiCanonWords (randQueries c) = randQueries c
  hrand_nodup : ∀ c, (randQueries c).Nodup
  hdisjoint : ∀ c x, x ∈ keepQueries c → x ∉ randQueries c
  buildGuessInput : DHPSIBuildInput F.Desc → DHPSIGuessInput F.Desc V
  hbuild_poly : ComputableInPolyTime buildGuessInput
    (encDHPSIBuildInput F.Desc F.encDesc) (encDHPSIGuessInput F.encDesc encV)

private noncomputable def dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    FunctionOracleComp Unit (DHPSIChoice × List (List Bool × List Bool)) := do
  let choice ← spec.env.choose n d
  let hKeep ← dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries choice)
  return (choice, hKeep)

private theorem isOraclePPTOn_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsOraclePPTOn (encDHPSISetupInput F.encDesc) (encProd encDHPSIChoice encDHPSIHashPairs)
      (fun p : ℕ × F.Desc => dhpsiSpecStage1 F spec p.1 p.2) := by
  unfold dhpsiSpecStage1
  refine spec.henv.1.bind_with ?_
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice)
  have hh := isOraclePPTOn_dhpsiQueryHashes
    (computableInPolyTime_dhpsiHashLen F hp.fst'.snd') (spec.hkeep_poly.comp hp.snd')
  refine hh.bind_with ?_
  have hq := ComputableInPolyTime.id'
    (encIn := encProd (encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice) encDHPSIHashPairs)
  exact (hq.fst'.snd'.prod hq.snd').isOraclePPTOn

private noncomputable def dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (args : DHPSIDDHArgs F.Desc) : ProbComp Bool := do
  if dhpsiHasAtInKeep (spec.keepQueries args.choice) args.st1 then
    return false
  else
    let caller : DHPSIROCaller F.Desc :=
      ⟨args.secParam, args.groupParameters, args.vWord, args.idx⟩
    let st₁' := if dhpsiPPTOracleInv F caller args.st1 then args.st1 else []
    let (_, st₂) ← ((dhpsiQueryHashes (dhpsiHashLen F args.groupParameters)
      (spec.randQueries args.choice)).runState (dhpsiPPTOracle F caller)).run st₁'
    let randWords ← (spec.randQueries args.choice).mapM
      (dhpsiBuildRandWord F args.secParam args.groupParameters args.uWord args.wWord st₂)
    let keepEntries := dhpsiBuildKeepEntries F args.groupParameters args.uWord args.localExp
      (spec.keepQueries args.choice) st₁'
    let gIn := spec.buildGuessInput
      ⟨args.secParam, args.groupParameters, args.choice, args.localExp, keepEntries, randWords⟩
    let st₂' := if dhpsiPPTOracleInv F caller st₂ then st₂ else []
    let (b, _) ← ((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run st₂'
    return b

private noncomputable def dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) : F.DDHDistinguisher := fun n d u v w => do
  let idx ← ProbComp.sampleModIndex (n + (encNat (Q n)).length) (Q n)
  let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
  let ((choice, _), st₁) ←
    ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
  let localExp ← F.sampleNonzeroExp n d
  dhpsiSpecAfterStage1 F spec
    ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩

private theorem isPPTOn_dhpsiSpec_stage3 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    let encA := encDHPSIDDHArgs F.Desc F.encDesc
    let encS2 := encProd (encProd encA (encProd encDHPSIHashPairs (encList encDHPSIROEntry)))
      (encList encBits)
    IsPPTOn encS2 encBool fun q => do
      let a := q.1.1
      let st₂ := q.1.2.2
      let caller : DHPSIROCaller F.Desc := ⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩
      let st₁' := if dhpsiPPTOracleInv F caller a.st1 then a.st1 else []
      let keepEntries := dhpsiBuildKeepEntries F a.groupParameters a.uWord a.localExp
        (spec.keepQueries a.choice) st₁'
      let gIn := spec.buildGuessInput
        ⟨a.secParam, a.groupParameters, a.choice, a.localExp, keepEntries, q.2⟩
      let st₂' := if dhpsiPPTOracleInv F caller st₂ then st₂ else []
      let res ← ((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run st₂'
      return res.1 := by
  intro encA encS2
  have hp := ComputableInPolyTime.id' (encIn := encS2)
  have ha := hp.fst'.fst'
  have hn := encDHPSIDDHArgs_secParam_polyTime F.Desc F.encDesc ha
  have hd := encDHPSIDDHArgs_groupParameters_polyTime F.Desc F.encDesc ha
  have hu := encDHPSIDDHArgs_uWord_polyTime F.Desc F.encDesc ha
  have hv := encDHPSIDDHArgs_vWord_polyTime F.Desc F.encDesc ha
  have hidx := encDHPSIDDHArgs_idx_polyTime F.Desc F.encDesc ha
  have hch := encDHPSIDDHArgs_choice_polyTime F.Desc F.encDesc ha
  have hl := encDHPSIDDHArgs_localExp_polyTime F.Desc F.encDesc ha
  have hst1 := encDHPSIDDHArgs_st1_polyTime F.Desc F.encDesc ha
  have hcaller : ComputableInPolyTime (fun q =>
      (⟨q.1.1.secParam, q.1.1.groupParameters, q.1.1.vWord, q.1.1.idx⟩ : DHPSIROCaller F.Desc))
      encS2 (encDHPSIROCaller F.Desc F.encDesc) :=
    encDHPSIROCaller_mk_polyTime F.Desc F.encDesc hn hd hv hidx
  have hst1' := (computableInPolyTime_dhpsiPPTOracleInv F hcaller hst1).ite' hst1 (.const [])
  have hkeep := computableInPolyTime_dhpsiBuildKeepEntries F hd hu hl
    (spec.hkeep_poly.comp hch) hst1'
  have hgIn := spec.hbuild_poly.comp
    (encDHPSIBuildInput_mk_polyTime F.Desc F.encDesc hn hd hch hl hkeep hp.snd')
  have hst2 := hp.fst'.snd'.snd'
  have hst2' := (computableInPolyTime_dhpsiPPTOracleInv F hcaller hst2).ite' hst2 (.const [])
  refine ((isPPTOn_runState_dhpsiPPTOracle F spec.henv.2 hcaller hgIn hst2' fun c => ?_).map_with
    (f := fun _ (res : Bool × List DHPSIROEntry) => res.1)
    (ComputableInPolyTime.id'
      (encIn := encProd encS2 (encProd encBool (encList encDHPSIROEntry)))).snd'.fst').congr
    fun _ => ?_
  · split_ifs with h
    · exact h
    · simp [dhpsiPPTOracleInv]
  · simp only [map_eq_bind_pure_comp, Function.comp_def]

private theorem isPPTOn_dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsPPTOn (encDHPSIDDHArgs F.Desc F.encDesc) encBool (dhpsiSpecAfterStage1 F spec) := by
  let encA := encDHPSIDDHArgs F.Desc F.encDesc
  have ha := ComputableInPolyTime.id' (encIn := encA)
  have hn := encDHPSIDDHArgs_secParam_polyTime F.Desc F.encDesc ha
  have hd := encDHPSIDDHArgs_groupParameters_polyTime F.Desc F.encDesc ha
  have hv := encDHPSIDDHArgs_vWord_polyTime F.Desc F.encDesc ha
  have hidx := encDHPSIDDHArgs_idx_polyTime F.Desc F.encDesc ha
  have hch := encDHPSIDDHArgs_choice_polyTime F.Desc F.encDesc ha
  have hst1 := encDHPSIDDHArgs_st1_polyTime F.Desc F.encDesc ha
  unfold dhpsiSpecAfterStage1
  refine IsPPTOn.cond (computableInPolyTime_dhpsiHasAtInKeep (spec.hkeep_poly.comp hch) hst1)
    (ComputableInPolyTime.const false).isPPTOn ?_
  have hcaller : ComputableInPolyTime (fun a =>
      (⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩ : DHPSIROCaller F.Desc))
      encA (encDHPSIROCaller F.Desc F.encDesc) :=
    encDHPSIROCaller_mk_polyTime F.Desc F.encDesc hn hd hv hidx
  have hst1' := (computableInPolyTime_dhpsiPPTOracleInv F hcaller hst1).ite' hst1 (.const [])
  have hprog := isOraclePPTOn_dhpsiQueryHashes
    (ComputableInPolyTime.fst encUnary (encList encBits))
    (ComputableInPolyTime.snd encUnary (encList encBits))
  have hprep := (computableInPolyTime_dhpsiHashLen F hd).prod (spec.hrand_poly.comp hch)
  refine (isPPTOn_runState_dhpsiPPTOracle F hprog hcaller hprep hst1' fun a => ?_).bind_with ?_
  · split_ifs with h
    · exact h
    · simp [dhpsiPPTOracleInv]
  · have hq := ComputableInPolyTime.id'
      (encIn := encProd encA (encProd encDHPSIHashPairs (encList encDHPSIROEntry)))
    have hqa := hq.fst'
    refine (isPPTOn_dhpsiBuildRandWords F
      (encDHPSIDDHArgs_secParam_polyTime F.Desc F.encDesc hqa)
      (encDHPSIDDHArgs_groupParameters_polyTime F.Desc F.encDesc hqa)
      (encDHPSIDDHArgs_uWord_polyTime F.Desc F.encDesc hqa)
      (encDHPSIDDHArgs_wWord_polyTime F.Desc F.encDesc hqa) hq.snd'.snd'
      (spec.hrand_poly.comp (encDHPSIDDHArgs_choice_polyTime F.Desc F.encDesc hqa))).bind_with ?_
    exact isPPTOn_dhpsiSpec_stage3 F spec

private theorem isPPT_dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {Q : ℕ → ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    (dhpsiSpecToDDH F spec Q).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith dhpsiSpecToDDH
  have ddx := ComputableInPolyTime.id' (encIn := F.encDDHInput)
  have hn := F.encDDHInput_secParam_polyTime ddx
  have hQb := ComputableInPolyTime.unary_to_binary.comp (hQ.comp hn)
  have hw := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hQb)
  refine (isPPTOn_sampleModIndex hw (hQ.comp hn)).bind_with ?_
  have h1 := ComputableInPolyTime.id' (encIn := encProd F.encDDHInput encUnary)
  have htc1 : ComputableInPolyTime (fun p : F.DDHInput × ℕ =>
      (⟨p.1.secParam, p.1.groupParameters, F.encode p.1.groupParameters p.1.rightPublic,
        p.2⟩ : DHPSIROCaller F.Desc))
      (encProd F.encDDHInput encUnary) (encDHPSIROCaller F.Desc F.encDesc) :=
    encDHPSIROCaller_mk_polyTime F.Desc F.encDesc (F.encDDHInput_secParam_polyTime h1.fst')
      (F.encDDHInput_groupParameters_polyTime h1.fst')
      (F.encDDHInput_rightPublic_polyTime h1.fst') h1.snd'
  refine (isPPTOn_runState_dhpsiPPTOracle F (isOraclePPTOn_dhpsiSpecStage1 F spec) htc1
    ((F.encDDHInput_secParam_polyTime h1.fst').prod
      (F.encDDHInput_groupParameters_polyTime h1.fst'))
    (ComputableInPolyTime.const []) (fun _ => rfl)).bind_with ?_
  have h2 := ComputableInPolyTime.id' (encIn := encProd (encProd F.encDDHInput encUnary)
    (encProd (encProd encDHPSIChoice encDHPSIHashPairs) (encList encDHPSIROEntry)))
  refine (F.isPPTOn_sampleNonzeroExp
    (F.encDDHInput_secParam_polyTime h2.fst'.fst')
    (F.encDDHInput_groupParameters_polyTime h2.fst'.fst')).bind_with ?_
  have h3 := ComputableInPolyTime.id' (encIn := encProd (encProd (encProd F.encDDHInput encUnary)
    (encProd (encProd encDHPSIChoice encDHPSIHashPairs) (encList encDHPSIROEntry))) encNat)
  have d3 := h3.fst'.fst'.fst'
  have hargs := encDHPSIDDHArgs_mk_polyTime F.Desc F.encDesc
    (F.encDDHInput_secParam_polyTime d3) (F.encDDHInput_groupParameters_polyTime d3)
    (F.encDDHInput_leftPublic_polyTime d3) (F.encDDHInput_rightPublic_polyTime d3)
    (F.encDDHInput_candidateShared_polyTime d3)
    h3.fst'.fst'.snd' h3.fst'.snd'.fst'.fst' h3.snd' h3.fst'.snd'.snd'
  exact (isPPTOn_dhpsiSpecAfterStage1 F spec).preprocess hargs

private noncomputable def dhpsiHybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d))
    (st : List ((Unit × List Bool) × List Bool)) (limit : ℕ) (y : List Bool) :
    PMF (List Bool) :=
  if dhpsiQueryRank st y < limit then
    PMF.pure (dhpsiBlindWord F d a.val ((st.lookup ((), y)).getD []))
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

private noncomputable def dhpsiHybridGame (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (limit : ℕ) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let ((choice, hKeep), st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (_, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
  let randWords ← (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ limit)
  let keepEntries := hKeep.map fun p =>
    (p.1, p.2, dhpsiBlindWord F d a.val p.2,
      dhpsiBlindWord F d (localExp * a.val) p.2)
  let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
  (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₂).map Prod.fst

private def dhpsiScalarInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : Prop :=
  ∀ e ∈ st, e.isAt = false →
    e.elemWord = F.encode d ((e.scalar : ZMod (F.order d)) • F.generator d)

private theorem advantage_bind_sampleModIndex_fin_le (n M : ℕ) [NeZero M] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModIndex (n + (encNat M).length) M)).bind k)
      ((PMF.uniformOfFintype (Fin M)).bind fun i => k i.val) ≤ 1 / 2 ^ n := by
  have h0 : 0 < M := NeZero.pos M
  rw [ProbComp.sampleModIndex_eq_sampleModNat _ h0]
  have hmod : (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind k =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind
        fun r => k (r % M) := by
    rw [ProbComp.eval_sampleModNat, PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    dsimp only [Function.comp_def]
    rw [Nat.mod_mod]
  rw [hmod]
  exact advantage_bind_sampleModNat_fin_le n M (fun i : Fin M => k i.val)

private theorem dhpsiUnifiedOracle_preserves_inv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiScalarInv F d st)
    (res : List Bool × List DHPSIROEntry)
    (hm : res ∈ (dhpsiUnifiedOracle F d idx req st).support) :
    dhpsiEntryIdxInv idx res.2 ∧ dhpsiScalarInv F d res.2 ∧
      res.2.length ≤ st.length + 1 ∧ ∀ e ∈ st, e ∈ res.2 := by
  simp only [dhpsiUnifiedOracle] at hm
  by_cases hf : (st.find? fun e => e.query == req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm
    rcases hm with rfl
    exact ⟨hi, hs, Nat.le_succ _, fun _ h => h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image,
      PMF.mem_support_uniformOfFintype, true_and] at hm
    rcases hm with ⟨t, rfl⟩
    have hq : req.2 ∉ st.map DHPSIROEntry.query := fun hm' => by
      rcases List.mem_map.mp hm' with ⟨e, he, hqe⟩
      exact hf (List.find?_isSome.mpr ⟨e, he, beq_iff_eq.mpr hqe⟩)
    refine ⟨dhpsiEntryIdxInv_cons hi hq, fun e he _ => ?_, le_rfl,
      fun _ h => List.mem_cons_of_mem _ h⟩
    rcases List.mem_cons.mp he with rfl | he'
    · simp
    · exact hs e he' (by assumption)

private theorem runWith_dhpsiUnifiedOracle_inv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiScalarInv F d st)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' ∧ dhpsiScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx)
    (fun st' => dhpsiEntryIdxInv idx st' ∧ dhpsiScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st')
    (fun q s ⟨hi', hs', hsub⟩ a s' hres =>
      let ⟨hi'', hs'', _, hstep⟩ :=
        dhpsiUnifiedOracle_preserves_inv F d idx q s hi' hs' (a, s') hres
      ⟨hi'', hs'', fun e he => hstep e (hsub e he)⟩)
    p st ⟨hi, hs, fun _ h => h⟩ r st' hm

private theorem runWith_dhpsiUnifiedOracle_to_exact_from (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (s₀ : List DHPSIROEntry)
    (hs₀ : dhpsiEntryIdxInv idx s₀) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p s₀).bind fun (a, st) =>
        (dhpsiRelate F d st).map (a, ·)) =
      (dhpsiRelate F d s₀).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx) p
          st'.2).map fun (a, st) => (a, (st'.1, st)) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (dhpsiUnifiedOracle F d idx)
    (fun q s' => (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
      fun z => (z.1, (s'.1, z.2)))
    (dhpsiRelate F d) (dhpsiEntryIdxInv idx) (dhpsiUnifiedOracle_entryIdxInv_step F d idx)
    (runWith_dhpsiUnifiedOracle_step F d idx) p s₀ hs₀
  refine hsim.trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨b, st⟩ => ?_)
  exact runWith_dhpsiExactOracle_prod F d idx p b st

private noncomputable def dhpsiExactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry) (y : List Bool) :
    PMF (List Bool) :=
  let found := st.find? fun e => e.query == y
  if found.isSome then
    let e := found.getD ⟨false, false, [], [], 0⟩
    if e.isBefore then PMF.pure (F.encode d ((e.scalar : ZMod (F.order d)) • u))
    else if e.isAt then PMF.pure (F.encode d w)
    else (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)
  else (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

private theorem advantage_bind_dhpsiExactRandWord_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (y : List Bool) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind k)
      ((dhpsiExactRandWord F d u w st y).bind k) ≤ 1 / 2 ^ n := by
  dsimp only [dhpsiBuildRandWord, dhpsiExactRandWord]
  have hrand : Game.advantage
      ((ProbComp.eval ((fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$>
        F.sampleExp n d)).bind k)
      (((PMF.uniformOfFintype (ZMod (F.order d))).map fun s =>
        F.encode d (s • F.generator d)).bind k) ≤ 1 / 2 ^ n := by
    simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_def, dhpsiBlindWord_encode,
      ZMod.natCast_mod] using F.advantage_bind_sampleExp_le n d fun t =>
      k (F.encode d (t • F.generator d))
  by_cases hf : (st.find? fun e => e.query == y).isSome
  · simp only [hf, ↓reduceIte]
    by_cases hb : ((st.find? fun e => e.query == y).getD ⟨false, false, [], [], 0⟩).isBefore
    · simp [hb, ProbComp.eval_pure, PMF.pure_bind, dhpsiBlindWord_encode]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : ((st.find? fun e => e.query == y).getD ⟨false, false, [], [], 0⟩).isAt
      · simp [ha, ProbComp.eval_pure, PMF.pure_bind]
      · simpa only [ha, Bool.false_eq_true, ↓reduceIte] using hrand
  · simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hrand

private theorem advantage_bind_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys : List (List Bool)) (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (ys.mapM (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st))).bind
        k)
      ((ys.mapM (dhpsiExactRandWord F d u w st)).bind k) ≤ (ys.length : ℝ≥0) / 2 ^ n := by
  induction ys generalizing k with
  | nil => simp [PMF.pure_bind]
  | cons y ys ih =>
    simp only [List.mapM_cons, List.length_cons]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
    refine (Game.advantage_triangle _
      ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind
        fun a => (ys.mapM (dhpsiExactRandWord F d u w st)).bind
          fun as => k (a :: as)) _).trans ?_
    have hA : Game.advantage
        ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind
          fun a => (ProbComp.eval (ys.mapM
            (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st))).bind
              fun as => k (a :: as))
        ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind
          fun a => (ys.mapM (dhpsiExactRandWord F d u w st)).bind
            fun as => k (a :: as)) ≤ (ys.length : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun a => ih fun as => k (a :: as)
    have hB := advantage_bind_dhpsiExactRandWord_le F n d u w st y
      fun a => (ys.mapM (dhpsiExactRandWord F d u w st)).bind fun as => k (a :: as)
    refine (add_le_add hA hB).trans_eq ?_
    rw [← add_div, Nat.cast_add_one]

private noncomputable def dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← if isReal then PMF.pure (a * b) else PMF.uniformOfFintype (ZMod (F.order d))
  let uWord := F.encode d (a • F.generator d)
  let vWord := F.encode d (b • F.generator d)
  let ((choice, _), st₁) ←
    ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx) (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then
    return false
  else
    let (_, st₂) ← ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
    let randWords ← (spec.randQueries choice).mapM
      (dhpsiExactRandWord F d (a • F.generator d) (c • F.generator d) st₂)
    let keepEntries :=
      dhpsiBuildKeepEntries F d uWord localExp (spec.keepQueries choice) st₁
    let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
    (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx) (spec.env.guess gIn) st₂).map Prod.fst

private noncomputable def dhpsiUnifiedRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) (st : List DHPSIROEntry)
    (y : List Bool) : PMF (List Bool) :=
  let found := st.find? fun e => e.query == y
  if found.isSome then
    let e := found.getD ⟨false, false, [], [], 0⟩
    if e.isBefore then
      PMF.pure (F.encode d ((e.scalar : ZMod (F.order d)) • (a • F.generator d)))
    else if e.isAt then
      if isReal then PMF.pure (F.encode d ((a * (e.scalar : ZMod (F.order d))) • F.generator d))
      else PMF.pure (F.encode d (cRand • F.generator d))
    else (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)
  else (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

private noncomputable def dhpsiSpecUnifiedGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let cRand ← PMF.uniformOfFintype (ZMod (F.order d))
  let ((choice, _), st₁) ←
    ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then
    return false
  else
    let (_, st₂) ← ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
    let randWords ← (spec.randQueries choice).mapM
      (dhpsiUnifiedRandWord F d isReal a cRand st₂)
    let keepEntries :=
      dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
        (spec.keepQueries choice) st₁
    let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).map Prod.fst

private def dhpsiFullScalarInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : Prop :=
  ∀ e ∈ st, e.elemWord = F.encode d ((e.scalar : ZMod (F.order d)) • F.generator d)

private theorem dhpsiUnifiedOracle_preserves_fullScalarInv
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (idx : ℕ) (req : Unit × List Bool)
    (st : List DHPSIROEntry) (hs : dhpsiFullScalarInv F d st)
    (res : List Bool × List DHPSIROEntry)
    (hm : res ∈ (dhpsiUnifiedOracle F d idx req st).support) :
    dhpsiFullScalarInv F d res.2 := by
  simp only [dhpsiUnifiedOracle] at hm
  by_cases hf : (st.find? fun e => e.query == req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm
    rcases hm with rfl; exact hs
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image,
      PMF.mem_support_uniformOfFintype, true_and] at hm
    rcases hm with ⟨t, rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · simp
    · exact hs e he'

private theorem runWith_dhpsiUnifiedOracle_fullScalarInv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hs : dhpsiFullScalarInv F d st) {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiFullScalarInv F d st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx) (dhpsiFullScalarInv F d)
    (fun q s hs' a s' hres =>
      dhpsiUnifiedOracle_preserves_fullScalarInv F d idx q s hs' (a, s') hres)
    p st hs r st' hm

private theorem dhpsiEntryIdxInv_isBefore_not_isAt {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e : DHPSIROEntry} (he : e ∈ st)
    (hb : e.isBefore = true) : e.isAt = false := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  have h1 := (hinv.2 i hi).1
  have h2 := (hinv.2 i hi).2
  rw [hb] at h2
  have hlt : st.length - 1 - i < idx := of_decide_eq_true h2.symm
  rw [h1]; exact decide_eq_false (by omega)

private theorem dhpsiEntryIdxInv_isAt_unique {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e₁ e₂ : DHPSIROEntry} (h₁ : e₁ ∈ st) (h₂ : e₂ ∈ st)
    (ha₁ : e₁.isAt = true) (ha₂ : e₂.isAt = true) : e₁ = e₂ := by
  rcases List.mem_iff_getElem.mp h₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp h₂ with ⟨i₂, hi₂, rfl⟩
  have hk₁ : st.length - 1 - i₁ = idx := of_decide_eq_true ((hinv.2 i₁ hi₁).1.symm.trans ha₁)
  have hk₂ : st.length - 1 - i₂ = idx := of_decide_eq_true ((hinv.2 i₂ hi₂).1.symm.trans ha₂)
  have heq : i₁ = i₂ := by omega
  subst heq; rfl

private theorem dhpsiHasAtInKeep_map_maskAt (xs : List (List Bool)) (st : List DHPSIROEntry) :
    dhpsiHasAtInKeep xs (st.map dhpsiMaskAt) = dhpsiHasAtInKeep xs st := by
  unfold dhpsiHasAtInKeep
  refine congrArg (List.any xs) (funext fun q => ?_)
  rw [find?_map_dhpsiMaskAt]
  cases st.find? fun e => e.query == q with
  | none => rfl
  | some e => cases h : e.isAt <;> simp [dhpsiMaskAt, h]

private theorem dhpsiBuildKeepEntries_map_maskAt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool))
    (st : List DHPSIROEntry) (hkeep : dhpsiHasAtInKeep xs st = false) :
    dhpsiBuildKeepEntries F d uWord localExp xs (st.map dhpsiMaskAt) =
      dhpsiBuildKeepEntries F d uWord localExp xs st := by
  unfold dhpsiBuildKeepEntries
  refine List.map_congr_left fun q hq => ?_
  have hnot : ((st.find? fun e => e.query == q).getD ⟨false, false, [], [], 0⟩).isAt = false := by
    by_contra htrue
    have htrue' : ((st.find? fun e => e.query == q).getD
        ⟨false, false, [], [], 0⟩).isAt = true := Bool.eq_true_of_not_eq_false htrue
    have hany : dhpsiHasAtInKeep xs st = true :=
      List.any_eq_true.mpr ⟨q, hq, htrue'⟩
    rw [hany] at hkeep; cases hkeep
  rw [find?_map_dhpsiMaskAt]
  cases h : st.find? fun e => e.query == q with
  | none => rfl
  | some e =>
    simp only [h, Option.getD_some] at hnot
    simp [dhpsiMaskAt, hnot]

private theorem dhpsiUnifiedRandWord_eq_exactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) {idx : ℕ}
    {st : List DHPSIROEntry} (hinv : dhpsiEntryIdxInv idx st) {b : ZMod (F.order d)}
    {st' : List DHPSIROEntry} (hrel : (b, st') ∈ (dhpsiRelate F d st).support) (y : List Bool) :
    dhpsiUnifiedRandWord F d isReal a cRand st y =
      dhpsiExactRandWord F d (a • F.generator d)
        ((if isReal then a * b else cRand) • F.generator d) st' y := by
  dsimp only [dhpsiRelate] at hrel
  rcases hfat : st.find? (·.isAt) with _ | eAt <;> rw [hfat] at hrel
  · simp only [PMF.support_map, Set.mem_image, PMF.mem_support_uniformOfFintype, true_and,
      Prod.mk.injEq] at hrel
    rcases hrel with ⟨_, _, rfl⟩
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord]
    rcases hfy : st.find? fun e => e.query == y with _ | eY
    · simp [hfy]
    · have heY := List.mem_of_find?_eq_some hfy
      have haY : eY.isAt = false :=
        Bool.eq_false_iff.mpr (by simpa using List.find?_eq_none.mp hfat eY heY)
      cases hb : eY.isBefore <;> simp [hfy, hb, haY]
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrel
    rcases hrel with ⟨rfl, rfl⟩
    have heAt := List.mem_of_find?_eq_some hfat
    have haAt : eAt.isAt = true := by simpa using List.find?_some hfat
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord]
    rw [find?_map_dhpsiMaskAt]
    rcases hfy : st.find? fun e => e.query == y with _ | eY
    · simp [hfy]
    · have heY := List.mem_of_find?_eq_some hfy
      cases hb : eY.isBefore
      · cases ha : eY.isAt
        · simp [hfy, hb, ha, dhpsiMaskAt]
        · have heq := dhpsiEntryIdxInv_isAt_unique hinv heY heAt ha haAt
          subst heq; cases isReal <;> simp [hfy, hb, ha, dhpsiMaskAt]
      · have haY := dhpsiEntryIdxInv_isBefore_not_isAt hinv heY hb
        simp [hfy, hb, dhpsiMaskAt, haY]

private theorem dhpsiSpecStage3_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (idx : ℕ)
    (gIn : DHPSIGuessInput F.Desc V) {st₂ : List DHPSIROEntry} (hi₂ : dhpsiEntryIdxInv idx st₂) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).map Prod.fst =
      (dhpsiRelate F d st₂).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess gIn) st'.2).map Prod.fst := by
  have h1 := congrArg (PMF.map Prod.fst)
    (runWith_dhpsiUnifiedOracle_to_exact_from F d idx (spec.env.guess gIn) st₂ hi₂)
  have hL : ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).bind
      fun (a, st) => (dhpsiRelate F d st).map (a, ·)).map Prod.fst =
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).map
        Prod.fst := by
    rw [PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun ⟨a, st⟩ => ?_)).trans (PMF.bind_pure_comp _ _)
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]
  have hR : ((dhpsiRelate F d st₂).bind fun st' =>
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
        (spec.env.guess gIn) st'.2).map fun (a, st) => (a, (st'.1, st))).map Prod.fst =
      (dhpsiRelate F d st₂).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess gIn) st'.2).map Prod.fst := by
    rw [PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun st' => by
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind])
  exact hL.symm.trans (h1.trans hR)

private theorem runWith_dhpsiUnifiedOracle_entryIdxInv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx) (dhpsiEntryIdxInv idx)
    (dhpsiUnifiedOracle_entryIdxInv_step F d idx) p st hi r st' hm

private theorem dhpsiSpecStage2_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (isReal : Bool)
    (a cRand : ZMod (F.order d)) (choice : DHPSIChoice) (localExp : ℕ)
    (st₁ : List DHPSIROEntry) (hi₁ : dhpsiEntryIdxInv idx st₁) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
        (fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind fun randWords =>
              let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                localExp (spec.keepQueries choice) st₁
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) =
      (dhpsiRelate F d st₁).bind fun st₁' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st₁'.1 • F.generator d)) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁'.2).bind
            fun (_, st₂') =>
              ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
                ((if isReal then a * st₁'.1 else cRand) • F.generator d) st₂')).bind
                  fun randWords =>
                    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                      localExp (spec.keepQueries choice) st₁
                    let gIn := spec.buildGuessInput
                      ⟨n, d, choice, localExp, keepEntries, randWords⟩
                    (ProbOracleComp.runWith (dhpsiExactOracle F d
                      (F.encode d (st₁'.1 • F.generator d)) idx)
                      (spec.env.guess gIn) st₂').map Prod.fst := by
  let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
    (spec.keepQueries choice) st₁
  let K : ZMod (F.order d) × List DHPSIROEntry → Game := fun st' =>
    ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
      ((if isReal then a * st'.1 else cRand) • F.generator d) st'.2)).bind fun randWords =>
        let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess gIn) st'.2).map Prod.fst
  have hbody : ∀ res ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
      ((spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand res.2)).bind
        (fun randWords =>
          let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
          (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
            (spec.env.guess gIn) res.2).map Prod.fst) =
      (dhpsiRelate F d res.2).bind K := by
    intro ⟨_, st₂⟩ hm
    have hi₂ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ st₁ hi₁ hm
    have h1 : ((spec.randQueries choice).mapM
          (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind (fun randWords =>
            let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
            (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
              (spec.env.guess gIn) st₂).map Prod.fst) =
        (dhpsiRelate F d st₂).bind fun st' =>
          ((spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind
            fun randWords =>
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiExactOracle F d
                (F.encode d (st'.1 • F.generator d)) idx)
                (spec.env.guess gIn) st'.2).map Prod.fst := by
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun rw => dhpsiSpecStage3_unified_eq_relate F spec d idx
        (spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, rw⟩) hi₂)
    refine h1.trans (Probability.PMF.bind_congr_on_support _ _ _ fun st' hrel => ?_)
    have hmap : (spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand st₂) =
        (spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
          ((if isReal then a * st'.1 else cRand) • F.generator d) st'.2) :=
      congrArg (fun f => (spec.randQueries choice).mapM f)
        (funext (dhpsiUnifiedRandWord_eq_exactRandWord F d isReal a cRand hi₂ hrel))
    exact congrArg (PMF.bind · _) hmap
  have hL : (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
          (fun (_, st₂) => (dhpsiRelate F d st₂).bind K) =
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
          fun (r, st₂) => (dhpsiRelate F d st₂).map (r, ·)).bind fun z => K z.2 := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨r, st₂⟩ => ?_)
    rw [PMF.bind_map]; rfl
  have hsim := congrArg (PMF.bind · fun z => K z.2)
    (runWith_dhpsiUnifiedOracle_to_exact_from F d idx
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁ hi₁)
  refine (Probability.PMF.bind_congr_on_support _ _ _ hbody).trans (hL.trans (hsim.trans ?_))
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun st₁' => ?_)
  rw [PMF.bind_map]; rfl

private theorem dhpsiSpecAfterStage1_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (isReal : Bool)
    (a cRand : ZMod (F.order d)) (choice : DHPSIChoice) (localExp : ℕ)
    (st₁ : List DHPSIROEntry) (hi₁ : dhpsiEntryIdxInv idx st₁) :
    (if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
        ((spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind
          fun randWords =>
            let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
              (spec.keepQueries choice) st₁
            let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
            (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
              (spec.env.guess gIn) st₂).map Prod.fst) =
    (dhpsiRelate F d st₁).bind fun st₁' =>
      if dhpsiHasAtInKeep (spec.keepQueries choice) st₁'.2 then PMF.pure false else
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st₁'.1 • F.generator d)) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁'.2).bind
            fun (_, st₂') =>
              ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
                ((if isReal then a * st₁'.1 else cRand) • F.generator d) st₂')).bind
                  fun randWords =>
                    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                      localExp (spec.keepQueries choice) st₁'.2
                    let gIn := spec.buildGuessInput
                      ⟨n, d, choice, localExp, keepEntries, randWords⟩
                    (ProbOracleComp.runWith (dhpsiExactOracle F d
                      (F.encode d (st₁'.1 • F.generator d)) idx)
                      (spec.env.guess gIn) st₂').map Prod.fst := by
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · have hk' : ∀ st₁' ∈ (dhpsiRelate F d st₁).support,
        dhpsiHasAtInKeep (spec.keepQueries choice) st₁'.2 = true := by
      intro st₁' hrel
      dsimp only [dhpsiRelate] at hrel
      rcases hfat : st₁.find? (·.isAt) with _ | _ <;> rw [hfat] at hrel
      · simp only [PMF.support_map, Set.mem_image, PMF.mem_support_uniformOfFintype, true_and]
          at hrel
        rcases hrel with ⟨_, -, rfl⟩; exact hkeep
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hrel
        rcases hrel with rfl; simpa [dhpsiHasAtInKeep_map_maskAt] using hkeep
    simp only [hkeep]
    refine ((Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hrel => ?_).trans
      (PMF.bind_const _ _)).symm
    simp only [hk' st₁' hrel, ↓reduceIte]
  · have hkf : dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = false :=
      Bool.eq_false_iff.mpr hkeep
    have hk' : ∀ st₁' ∈ (dhpsiRelate F d st₁).support,
        dhpsiHasAtInKeep (spec.keepQueries choice) st₁'.2 = false ∧
          dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries choice) st₁'.2 =
          dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries choice) st₁ := by
      intro st₁' hrel
      dsimp only [dhpsiRelate] at hrel
      rcases hfat : st₁.find? (·.isAt) with _ | _ <;> rw [hfat] at hrel
      · simp only [PMF.support_map, Set.mem_image, PMF.mem_support_uniformOfFintype, true_and]
          at hrel
        rcases hrel with ⟨_, rfl⟩; exact ⟨hkf, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hrel
        rcases hrel with rfl
        exact ⟨by simpa [dhpsiHasAtInKeep_map_maskAt] using hkf,
          dhpsiBuildKeepEntries_map_maskAt F d _ localExp _ st₁ hkf⟩
    simp only [hkeep]
    refine (dhpsiSpecStage2_unified_eq_relate F spec idx n d isReal a cRand choice localExp st₁
      hi₁).trans (Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hrel => ?_)
    obtain ⟨h1, h2⟩ := hk' st₁' hrel
    simp [h1, h2]

private theorem dhpsiSpecUnifiedGame_inner_eq_idxExact (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (isReal : Bool)
    (a cRand : ZMod (F.order d)) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
      fun ((choice, _), st₁) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind
        fun localExp =>
          if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
            (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
              (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
                fun (_, st₂) =>
                  ((spec.randQueries choice).mapM
                    (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind fun randWords =>
                      let keepEntries := dhpsiBuildKeepEntries F d
                        (F.encode d (a • F.generator d)) localExp (spec.keepQueries choice) st₁
                      let gIn := spec.buildGuessInput
                        ⟨n, d, choice, localExp, keepEntries, randWords⟩
                      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                        (spec.env.guess gIn) st₂).map Prod.fst) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx)
        (dhpsiSpecStage1 F spec n d) []).bind fun ((choice, _), st₁) =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
            if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
              (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx)
                (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
                  fun (_, st₂) =>
                    ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
                      ((if isReal then a * b else cRand) • F.generator d) st₂)).bind
                        fun randWords =>
                          let keepEntries := dhpsiBuildKeepEntries F d
                            (F.encode d (a • F.generator d)) localExp (spec.keepQueries choice)
                            st₁
                          let gIn := spec.buildGuessInput
                            ⟨n, d, choice, localExp, keepEntries, randWords⟩
                          (ProbOracleComp.runWith (dhpsiExactOracle F d
                            (F.encode d (b • F.generator d)) idx)
                            (spec.env.guess gIn) st₂).map Prod.fst := by
  let F_exact (b : ZMod (F.order d)) (res : (DHPSIChoice × List (List Bool × List Bool)) ×
      List DHPSIROEntry) : Game :=
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
      if dhpsiHasAtInKeep (spec.keepQueries res.1.1) res.2 then PMF.pure false else
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries res.1.1)) res.2).bind
            fun (_, st₂') =>
              ((spec.randQueries res.1.1).mapM (dhpsiExactRandWord F d (a • F.generator d)
                ((if isReal then a * b else cRand) • F.generator d) st₂')).bind
                  fun randWords =>
                    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                      localExp (spec.keepQueries res.1.1) res.2
                    let gIn := spec.buildGuessInput
                      ⟨n, d, res.1.1, localExp, keepEntries, randWords⟩
                    (ProbOracleComp.runWith (dhpsiExactOracle F d
                      (F.encode d (b • F.generator d)) idx)
                      (spec.env.guess gIn) st₂').map Prod.fst
  have hst1_mid :
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
        fun ((choice, _), st₁) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind
          fun localExp =>
            if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
                  fun (_, st₂) =>
                    ((spec.randQueries choice).mapM
                      (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind fun randWords =>
                        let keepEntries := dhpsiBuildKeepEntries F d
                          (F.encode d (a • F.generator d)) localExp (spec.keepQueries choice) st₁
                        let gIn := spec.buildGuessInput
                          ⟨n, d, choice, localExp, keepEntries, randWords⟩
                        (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                          (spec.env.guess gIn) st₂).map Prod.fst) =
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
        fun res => (dhpsiRelate F d res.2).bind fun st₁' => F_exact st₁'.1 (res.1, st₁'.2) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨choice, hKeep⟩, st₁⟩ hm => ?_
    have hi₁ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ []
      ⟨by simp, fun _ hi => by cases hi⟩ hm
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun localExp =>
      dhpsiSpecAfterStage1_unified_eq_relate F spec idx n d isReal a cRand choice localExp
        st₁ hi₁)
  have hst1 :
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
        fun res => (dhpsiRelate F d res.2).bind fun st₁' => F_exact st₁'.1 (res.1, st₁'.2)) =
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiSpecStage1 F spec n d) []).bind fun (r, st₁) =>
          (dhpsiRelate F d st₁).map (r, ·)).bind fun z => F_exact z.2.1 (z.1, z.2.2) := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨r, st₁⟩ => ?_)
    rw [PMF.bind_map]; rfl
  have hsim := congrArg (PMF.bind · fun z => F_exact z.2.1 (z.1, z.2.2))
    (runWith_dhpsiUnifiedOracle_to_exact F d idx (dhpsiSpecStage1 F spec n d))
  refine hst1_mid.trans (hst1.trans (hsim.trans ?_))
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [PMF.bind_map]; rfl

private theorem dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) :
    dhpsiSpecUnifiedGame F spec isReal idx n d = dhpsiSpecIdxExact F spec isReal idx n d := by
  dsimp only [dhpsiSpecUnifiedGame, dhpsiSpecIdxExact, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  cases isReal
  · rw [congrArg (PMF.bind _) (funext fun cRand =>
      dhpsiSpecUnifiedGame_inner_eq_idxExact F spec idx n d false a cRand), PMF.bind_comm]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [congrArg (PMF.bind _) (funext fun cRand =>
      dhpsiSpecUnifiedGame_inner_eq_idxExact F spec idx n d true a cRand)]
    simp only [↓reduceIte, PMF.bind_const, PMF.pure_bind]

private theorem summable_mul_toReal {α : Type} (p : PMF α) (f : α → Game) :
    Summable fun x => (p x).toReal * (f x true).toReal := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun x => ?_) (Probability.PMF.summable_toReal p)
  have hf : (f x true).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg hf

private theorem sub_apply_true_toReal_bind {α : Type} (p : PMF α) (f₁ f₂ : α → Game) :
    ((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal =
      ∑' x, (p x).toReal * ((f₁ x true).toReal - (f₂ x true).toReal) := by
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    ← (summable_mul_toReal p f₁).tsum_sub (summable_mul_toReal p f₂)]
  exact tsum_congr fun _ => by ring

private theorem mapM_pmf_congr {α β : Type} {xs : List α} {f g : α → PMF β}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure]
    rw [h x (List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem bind_mapM_single_special {α β γ : Type} (μ : PMF α) (sp : β → Bool)
    (f : α → β → PMF γ) (g : β → PMF γ) (h : α → γ)
    (hnormal : ∀ x, sp x = false → ∀ c, f c x = g x)
    (hspecial : ∀ x, sp x = true → (∀ c, f c x = PMF.pure (h c)) ∧ g x = μ.map h)
    (ys : List β) (hc : ys.countP sp ≤ 1) :
    μ.bind (fun c => ys.mapM (f c)) = ys.mapM g := by
  induction ys with
  | nil => simp [PMF.bind_const]
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure, List.countP_cons] at hc ⊢
    cases hy : sp y
    · simp only [hy] at hc
      have hfy : ∀ c, f c y = g y := hnormal y hy
      simp only [hfy]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind (g y)) (funext fun b => ?_)
      change (μ.bind fun c => (ys.mapM (f c)).map (b :: ·)) = (ys.mapM g).map (b :: ·)
      rw [← PMF.map_bind]
      exact congrArg (PMF.map _) (ih hc)
    · simp only [hy, ↓reduceIte] at hc
      have hrest : ∀ c, ys.mapM (f c) = ys.mapM g := fun c =>
        mapM_pmf_congr fun x hx =>
          hnormal x (Bool.eq_false_iff.mpr fun hxt => by
            have hpos : 0 < ys.countP sp := List.countP_pos_iff.mpr ⟨x, hx, hxt⟩
            omega) c
      obtain ⟨hfc, hgy⟩ := hspecial y hy
      simp only [hfc, hrest, PMF.pure_bind, hgy, PMF.map, PMF.bind_bind, Function.comp_def]

private theorem countP_le_one_of_nodup_unique {α : Type} (p : α → Bool) {xs : List α}
    (hn : xs.Nodup) (hu : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hn
    simp only [List.countP_cons]
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hn.2 fun a ha b hb => hu a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)
    · have h0 : xs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hy_p
        have heq := hu x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hx hy_p
        exact hn.1 (heq ▸ hy)
      simp [h0]

private theorem mem_map_query_of_erase_pairs {qs : List (List Bool)}
    {ps : List (List Bool × List Bool)} {st : List DHPSIROEntry}
    (hfst : ps.map Prod.fst = qs)
    (hpairs : ∀ p ∈ ps, (((), p.1), p.2) ∈ dhpsiEraseEntries st) :
    ∀ q ∈ qs, q ∈ st.map DHPSIROEntry.query := fun q hq => by
  rw [← hfst, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  have hmem := hpairs p hp
  simp only [dhpsiEraseEntries, List.mem_map, Prod.mk.injEq] at hmem
  rcases hmem with ⟨e, he, ⟨-, hqp⟩, _⟩
  exact hqp ▸ List.mem_map.mpr ⟨e, he, rfl⟩

private theorem dhpsiStage1_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc)
    {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)}
    {st₁ : List DHPSIROEntry}
    (hm : ((choice, hKeep), st₁) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiSpecStage1 F spec n d) []).support) :
    dhpsiEntryIdxInv idx st₁ ∧ dhpsiFullScalarInv F d st₁ ∧
      (∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query) ∧
      hKeep = (spec.keepQueries choice).map fun q =>
        (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD []) := by
  have hi₁ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ []
    ⟨by simp, fun _ hi => by cases hi⟩ hm
  have hs₁ := runWith_dhpsiUnifiedOracle_fullScalarInv F d idx _ [] (fun _ h => by cases h) hm
  have hro : ((choice, hKeep), dhpsiEraseEntries st₁) ∈
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []).support := by
    have hmap := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
    simp only [dhpsiEraseEntries, List.map_nil] at hmap
    rw [← hmap]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨((choice, hKeep), st₁), hm, rfl⟩
  simp only [dhpsiSpecStage1, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hro
  rcases hro with ⟨p₀, hm₀, p₁, hm₁, ⟨rfl, rfl⟩, heq⟩
  have hro₀ := (dhpsiROInv_runWith F d (spec.env.choose n d) ⟨by simp, fun _ h => by
    cases h⟩ hm₀).1
  obtain ⟨hro₁, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.keepQueries p₀.1)
    hro₀ hm₁
  rw [spec.hkeep_canon] at hfst
  have hmem := mem_map_query_of_erase_pairs hfst fun p hp => heq ▸ hpairs p hp
  have hk_eq : p₁.1 = (spec.keepQueries p₀.1).map fun q =>
      (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD []) := by
    rw [dhpsiQueryHashes_pairs_eq F d (spec.keepQueries p₀.1) hro₁
      (by rw [spec.hkeep_canon]; exact hfst) hpairs, spec.hkeep_canon, ← heq]
    refine List.map_congr_left fun q hq => ?_
    have hq' := hq
    rw [← hfst, List.mem_map] at hq'
    rcases hq' with ⟨p, hp, rfl⟩
    have hlookup : (dhpsiEraseEntries st₁).lookup ((), p.1) = some p.2 :=
      heq ▸ (List.lookup_eq_some_iff_mem hro₁.1).mpr (hpairs p hp)
    have henc := dhpsiCacheFunc_encode F d hro₁ (hpairs p hp)
    rw [← heq] at henc
    simp [hlookup, henc]
  exact ⟨hi₁, hs₁, hmem, hk_eq⟩

private theorem dhpsiStage2_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx : ℕ) (d : F.Desc)
    (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry} {ps : List (List Bool × List Bool)}
    (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hm : (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support) :
    dhpsiEntryIdxInv idx st₂ ∧ dhpsiFullScalarInv F d st₂ ∧
      (∀ e ∈ st₁, e ∈ st₂) ∧ (∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query) := by
  have hi₂ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ st₁ hi₁ hm
  have hs₂ := runWith_dhpsiUnifiedOracle_fullScalarInv F d idx _ st₁ hs₁ hm
  have hsub : ∀ e ∈ st₁, e ∈ st₂ := by
    intro e he
    exact (runWith_dhpsiUnifiedOracle_inv F d idx _ st₁ hi₁ (fun e he _ => hs₁ e he) hm).2.2 e he
  have hro : (ps, dhpsiEraseEntries st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice))
        (dhpsiEraseEntries st₁)).support := by
    rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₁]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(ps, st₂), hm, rfl⟩
  have hro₁ : dhpsiROInv F d (dhpsiEraseEntries st₁) := by
    refine ⟨?_, fun p hp => ?_⟩
    · simpa [dhpsiEraseEntries, List.map_map, Function.comp_def] using
        hi₁.1.map (f := fun q : List Bool => ((), q)) (fun _ _ h => by cases h; rfl)
    · simp only [dhpsiEraseEntries, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩
      exact ⟨(e.scalar : ZMod (F.order d)), hs₁ e he⟩
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₁ hro
  rw [spec.hrand_canon] at hfst
  exact ⟨hi₂, hs₂, hsub, mem_map_query_of_erase_pairs hfst hpairs⟩

private theorem dhpsiBuildKeepEntries_eq_hybridKeep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) (localExp : ℕ) (xs : List (List Bool))
    {st : List DHPSIROEntry} (hs : dhpsiFullScalarInv F d st)
    (hmem : ∀ q ∈ xs, q ∈ st.map DHPSIROEntry.query)
    {hKeep : List (List Bool × List Bool)}
    (hk : hKeep = xs.map fun q => (q, ((dhpsiEraseEntries st).lookup ((), q)).getD [])) :
    dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp xs st =
      hKeep.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
        dhpsiBlindWord F d (localExp * a.val) p.2) := by
  rw [hk, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨i, hi, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem q hq)
  have he := hs st[i] (List.getElem_mem hi)
  have hlook : (dhpsiEraseEntries st).lookup ((), q) = some st[i].elemWord := by
    rw [lookup_dhpsiEraseEntries, hfind]; rfl
  have h1 : dhpsiBlindWord F d st[i].scalar (F.encode d (a • F.generator d)) =
      dhpsiBlindWord F d a.val st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul,
      ZMod.natCast_zmod_val, mul_comm]
  have h2 : dhpsiBlindWord F d (localExp * st[i].scalar)
      (F.encode d (a • F.generator d)) = dhpsiBlindWord F d (localExp * a.val) st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul]
    push_cast; rw [ZMod.natCast_zmod_val, mul_right_comm]
  simp [hfind, hlook, h1, h2]

private theorem dhpsiUnifiedRandWord_true_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a cRand : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {y : List Bool} (hy : y ∈ st.map DHPSIROEntry.query) :
    dhpsiUnifiedRandWord F d true a cRand st y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st) (idx + 1) y := by
  obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
  have hrank := dhpsiQueryRank_eraseEntries_getElem hi hi_lt
  rw [hq_eq] at hrank
  have he := hs st[i] (List.getElem_mem hi_lt)
  have hlook : (dhpsiEraseEntries st).lookup ((), y) = some st[i].elemWord := by
    rw [lookup_dhpsiEraseEntries, hfind]; rfl
  have hidx := hi.2 i hi_lt
  dsimp only [dhpsiUnifiedRandWord, dhpsiHybridRandWord]
  rw [hfind, hlook, hrank, Option.getD_some, Option.isSome_some, Option.getD_some]
  by_cases hlt : st.length - 1 - i < idx
  · have hlt1 : st.length - 1 - i < idx + 1 := by omega
    have hb : st[i].isBefore = true := hidx.2.trans (decide_eq_true hlt)
    simp only [hb, hlt1, ↓reduceIte, he, dhpsiBlindWord_encode, smul_smul, ZMod.natCast_zmod_val,
      mul_comm]
  · by_cases heq : st.length - 1 - i = idx
    · have hlt1 : st.length - 1 - i < idx + 1 := by omega
      have hb : st[i].isBefore = false := hidx.2.trans (decide_eq_false hlt)
      have ha : st[i].isAt = true := hidx.1.trans (decide_eq_true heq)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ha, hlt1, he, dhpsiBlindWord_encode,
        ZMod.natCast_zmod_val, mul_smul]
    · have hnlt : ¬ st.length - 1 - i < idx + 1 := by omega
      have hb : st[i].isBefore = false := hidx.2.trans (decide_eq_false hlt)
      have ha : st[i].isAt = false := hidx.1.trans (decide_eq_false heq)
      simp [hb, ha, hnlt]

private theorem dhpsiUnifiedRandWord_false_nonAt_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st) (y : List Bool)
    (hat : ((st.find? fun e => e.query == y).getD ⟨false, false, [], [], 0⟩).isAt = false)
    (cRand : ZMod (F.order d)) :
    dhpsiUnifiedRandWord F d false a cRand st y =
      if y ∈ st.map DHPSIROEntry.query then
        dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y
      else
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d) := by
  by_cases hy : y ∈ st.map DHPSIROEntry.query
  · obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
    have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
    have he := hs st[i] (List.getElem_mem hi_lt)
    have hlook : (dhpsiEraseEntries st).lookup ((), y) = some st[i].elemWord := by
      rw [lookup_dhpsiEraseEntries, hfind]; rfl
    have hidx := hi.2 i hi_lt
    have ha : st[i].isAt = false := by simpa [hfind] using hat
    have hne : st.length - 1 - i ≠ idx := fun h => by
      have := hidx.1.symm.trans ha; simp [h] at this
    dsimp only [dhpsiUnifiedRandWord, dhpsiHybridRandWord]
    simp only [hy, ↓reduceIte]; rw [hfind, hlook, hrank]
    by_cases hlt : st.length - 1 - i < idx
    · have hb : st[i].isBefore = true := hidx.2.trans (decide_eq_true hlt)
      simp [hb, hlt, he, dhpsiBlindWord_encode, smul_smul, mul_comm]
    · have hb : st[i].isBefore = false := hidx.2.trans (decide_eq_false hlt)
      simp [hb, ha, hlt]
  · have hfn : (st.find? fun e => e.query == y) = none := List.find?_eq_none.mpr fun e he =>
      fun hq => hy (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
    simp [hy, dhpsiUnifiedRandWord, hfn]

private theorem dhpsiUnifiedRandWord_false_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {ys : List (List Bool)} (hnodup : ys.Nodup) (hmem : ∀ y ∈ ys, y ∈ st.map DHPSIROEntry.query) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun cRand =>
        ys.mapM (dhpsiUnifiedRandWord F d false a cRand st)) =
      ys.mapM (dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx) := by
  let sp : List Bool → Bool := fun y =>
    ((st.find? fun e => e.query == y).getD ⟨false, false, [], [], 0⟩).isAt
  have hcount : ys.countP sp ≤ 1 := by
    refine countP_le_one_of_nodup_unique sp hnodup fun y₁ hy₁ y₂ hy₂ hs₁ hs₂ => ?_
    obtain ⟨i₁, hi₁, hf₁, hq₁⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₁ hy₁)
    obtain ⟨i₂, hi₂, hf₂, hq₂⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₂ hy₂)
    simp only [sp, hf₁, hf₂, Option.getD_some] at hs₁ hs₂
    have heq := dhpsiEntryIdxInv_isAt_unique hi (List.getElem_mem hi₁) (List.getElem_mem hi₂)
      hs₁ hs₂
    rw [← hq₁, ← hq₂, heq]
  let target := fun y => if y ∈ st.map DHPSIROEntry.query then
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y
    else (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)
  have hmain : (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun cRand =>
      ys.mapM (dhpsiUnifiedRandWord F d false a cRand st)) = ys.mapM target := by
    refine bind_mapM_single_special (PMF.uniformOfFintype (ZMod (F.order d))) sp
      (fun cRand y => dhpsiUnifiedRandWord F d false a cRand st y) target
      (fun s => F.encode d (s • F.generator d))
      (fun y hy_sp cRand => dhpsiUnifiedRandWord_false_nonAt_eq F d a hi hs y hy_sp cRand)
      (fun y hy_sp => ?_) ys hcount
    have hy : y ∈ st.map DHPSIROEntry.query := by
      by_contra hy_n
      have hf : st.find? (fun e => e.query == y) = none := List.find?_eq_none.mpr fun e he =>
        fun hq => hy_n (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
      simp [sp, hf] at hy_sp
    obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
    have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
    have ha : st[i].isAt = true := by simpa [sp, hfind] using hy_sp
    have hb := dhpsiEntryIdxInv_isBefore_not_isAt hi (List.getElem_mem hi_lt)
    have hb' : st[i].isBefore = false := Bool.eq_false_iff.mpr fun h => by
      have := hb h; rw [ha] at this; cases this
    have heq_idx : st.length - 1 - i = idx := of_decide_eq_true ((hi.2 i hi_lt).1.symm.trans ha)
    refine ⟨fun cRand => ?_, ?_⟩
    · simp [dhpsiUnifiedRandWord, hfind, hb', ha]
    · dsimp only [target]; simp [hy, dhpsiHybridRandWord, hrank, heq_idx]
  exact hmain.trans (mapM_pmf_congr fun y hy => by dsimp only [target]; simp [hmem y hy])

private theorem dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (a : ZMod (F.order d))
    {idx : ℕ} (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry}
    (hi₂ : dhpsiEntryIdxInv idx st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂)
    (hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = true)
    (hmem_keep : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query)
    (hmem_rand : ∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query)
    {y : List Bool} (hy : y ∈ spec.randQueries choice) :
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) (idx + 1) y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) idx y := by
  unfold dhpsiHasAtInKeep at hkeep
  rcases List.any_eq_true.mp hkeep with ⟨q, hq_mem, hq_at⟩
  obtain ⟨i₀, hi₀, hf₀, hq₀⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_keep q hq_mem)
  have heq₀ : (st₁[i₀]).isAt = true := by simpa [hf₀] using hq_at
  obtain ⟨i₁, hi₁, h_eq₁⟩ := List.mem_iff_getElem.mp (hsub st₁[i₀] (List.getElem_mem hi₀))
  have hpos₀ : st₂.length - 1 - i₁ = idx :=
    of_decide_eq_true ((hi₂.2 i₁ hi₁).1.symm.trans (h_eq₁ ▸ heq₀))
  obtain ⟨j, hj, _, hqj⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_rand y hy)
  have hrank := hqj ▸ dhpsiQueryRank_eraseEntries_getElem hi₂ hj
  have hneq_qy : y ≠ q := fun h => spec.hdisjoint choice q hq_mem (h ▸ hy)
  have hneq_ji : j ≠ i₁ := fun h => by subst h; exact hneq_qy (by rw [← hqj, h_eq₁, hq₀])
  have hneq_rank : dhpsiQueryRank (dhpsiEraseEntries st₂) y ≠ idx := by rw [hrank]; omega
  dsimp only [dhpsiHybridRandWord]
  have hiff : (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx + 1) ↔
      (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx) := by omega
  simp [hiff]

private theorem dhpsiHybridGame_eq_unified (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (limit idx n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec limit n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let (_, st₂) ← ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
      let randWords ← (spec.randQueries choice).mapM
        (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) limit)
      let keepEntries := hKeep.map fun p =>
        (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2)
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst
        (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂)) := by
  dsimp only [dhpsiHybridGame, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have h1 := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
  rw [show dhpsiEraseEntries [] = [] from rfl] at h1
  rw [← h1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun p₁ => ?_)
  rcases p₁ with ⟨⟨choice, hKeep⟩, st₁⟩
  simp only [Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun localExp => ?_)
  have h2 := runWith_dhpsiUnifiedOracle_to_ro F d idx
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
  rw [← h2, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun p₂ => ?_)
  rcases p₂ with ⟨_, st₂⟩
  simp only [Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun randWords => ?_)
  have h3 := runWith_dhpsiUnifiedOracle_to_ro F d idx
    (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp, hKeep.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2),
      randWords⟩)) st₂
  rw [← h3]; simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem dhpsiDiff_keepTrue_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (choice : DHPSIChoice) (hKeep : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry)
    (localExp : ℕ) (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = true)
    (hmem_k : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) (idx + 1))).bind fun randWords =>
              let keepEntries := hKeep.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
                dhpsiBlindWord F d (localExp * a.val) p.2)
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) =
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) idx)).bind fun randWords =>
              let keepEntries := hKeep.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
                dhpsiBlindWord F d (localExp * a.val) p.2)
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
  obtain ⟨hi₂, _, hsub, hmem_r⟩ := dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
  exact congrArg (PMF.bind · _) (mapM_pmf_congr fun y hy =>
    dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep F spec d a choice hi₂ hsub hkeep
      hmem_k hmem_r hy)

private theorem dhpsiDiff_keepFalse_true_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (choice : DHPSIChoice) (hKeep : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry)
    (localExp : ℕ) (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hmem_k : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query)
    (hkeep_eq : hKeep = (spec.keepQueries choice).map fun q =>
      (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD [])) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiUnifiedRandWord F d true a cRand st₂)).bind fun randWords =>
              let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                localExp (spec.keepQueries choice) st₁
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) =
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) (idx + 1))).bind fun randWords =>
              let keepEntries := hKeep.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
                dhpsiBlindWord F d (localExp * a.val) p.2)
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) := by
  rw [dhpsiBuildKeepEntries_eq_hybridKeep F d a localExp (spec.keepQueries choice) hs₁
    hmem_k hkeep_eq, PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
  obtain ⟨hi₂, hs₂, _, hmem_r⟩ := dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
  have hmap : ∀ cRand : ZMod (F.order d), (spec.randQueries choice).mapM
      (dhpsiUnifiedRandWord F d true a cRand st₂) =
      (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂)
        (idx + 1)) := fun cRand => mapM_pmf_congr fun y hy =>
    dhpsiUnifiedRandWord_true_eq_hybridRandWord F d a cRand hi₂ hs₂ (hmem_r y hy)
  exact (congrArg (PMF.bind _) (funext fun cRand => congrArg (PMF.bind · _)
    (hmap cRand))).trans (PMF.bind_const _ _)

private theorem dhpsiDiff_keepFalse_false_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (choice : DHPSIChoice) (hKeep : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry)
    (localExp : ℕ) (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hmem_k : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query)
    (hkeep_eq : hKeep = (spec.keepQueries choice).map fun q =>
      (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD [])) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiUnifiedRandWord F d false a cRand st₂)).bind fun randWords =>
              let keepEntries := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d))
                localExp (spec.keepQueries choice) st₁
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) =
      ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun (_, st₂) =>
          ((spec.randQueries choice).mapM
            (dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) idx)).bind fun randWords =>
              let keepEntries := hKeep.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
                dhpsiBlindWord F d (localExp * a.val) p.2)
              let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
              (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                (spec.env.guess gIn) st₂).map Prod.fst) := by
  rw [dhpsiBuildKeepEntries_eq_hybridKeep F d a localExp (spec.keepQueries choice) hs₁
    hmem_k hkeep_eq, PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
  obtain ⟨hi₂, hs₂, _, hmem_r⟩ := dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
  rw [← PMF.bind_bind]
  exact congrArg (PMF.bind · _) (dhpsiUnifiedRandWord_false_eq_hybridRandWord F d a hi₂ hs₂
    (spec.hrand_nodup choice) hmem_r)

private theorem dhpsiSpecUnifiedGame_cRand_inner (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) :
    dhpsiSpecUnifiedGame F spec isReal idx n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d)
          []).bind fun ((choice, _), st₁) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind
            fun localExp => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
              if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
                (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                  (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
                    fun (_, st₂) => ((spec.randQueries choice).mapM
                      (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind fun randWords =>
                        let keepEntries := dhpsiBuildKeepEntries F d
                          (F.encode d (a • F.generator d)) localExp (spec.keepQueries choice) st₁
                        let gIn := spec.buildGuessInput
                          ⟨n, d, choice, localExp, keepEntries, randWords⟩
                        (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
                          (spec.env.guess gIn) st₂).map Prod.fst) := by
  dsimp only [dhpsiSpecUnifiedGame, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm]

private theorem dhpsiSpecUnifiedGame_diff_eq_hybrid (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) :
    ((dhpsiSpecUnifiedGame F spec true idx n d true).toReal -
        (dhpsiSpecUnifiedGame F spec false idx n d true).toReal) =
      ((dhpsiHybridGame F spec (idx + 1) n d true).toReal -
        (dhpsiHybridGame F spec idx n d true).toReal) := by
  rw [dhpsiSpecUnifiedGame_cRand_inner F spec true idx n d,
    dhpsiSpecUnifiedGame_cRand_inner F spec false idx n d,
    dhpsiHybridGame_eq_unified F spec (idx + 1) idx n d,
    dhpsiHybridGame_eq_unified F spec idx idx n d]
  dsimp only [Bind.bind, Pure.pure]
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind]
  refine tsum_congr fun a => congrArg ((_ : ℝ) * ·) ?_
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind]
  refine tsum_congr fun ⟨⟨choice, hKeep⟩, st₁⟩ => ?_
  by_cases hm₁ : ((choice, hKeep), st₁) ∈
      (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).support
  · refine congrArg ((_ : ℝ) * ·) ?_
    rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind]
    refine tsum_congr fun localExp => congrArg ((_ : ℝ) * ·) ?_
    obtain ⟨hi₁, hs₁, hmem_k, hkeep_eq⟩ := dhpsiStage1_unified_support_spec F spec idx n d hm₁
    by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
    · simp only [hkeep, ↓reduceIte, PMF.bind_const, sub_self]
      rw [dhpsiDiff_keepTrue_eq F spec idx n d a choice hKeep st₁ localExp hi₁ hs₁ hkeep hmem_k,
        sub_self]
    · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
      rw [dhpsiDiff_keepFalse_true_eq F spec idx n d a choice hKeep st₁ localExp hi₁ hs₁
          hmem_k hkeep_eq,
        dhpsiDiff_keepFalse_false_eq F spec idx n d a choice hKeep st₁ localExp hi₁ hs₁
          hmem_k hkeep_eq]
  · have hzero : (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d)
        []) ((choice, hKeep), st₁) = 0 := by simpa [PMF.mem_support_iff] using hm₁
    simp [hzero]

private theorem advantage_hybrid_telescope (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (M n : ℕ) [NeZero M] (d : F.Desc) :
    ((dhpsiHybridGame F spec M n d true).toReal - (dhpsiHybridGame F spec 0 n d true).toReal) =
      (M : ℝ) * ((((PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
        (((PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) true).toReal) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [sub_apply_true_toReal_bind, tsum_fintype, Finset.mul_sum]
  have hterm : ∀ i : Fin M, (M : ℝ) *
      ((PMF.uniformOfFintype (Fin M) i).toReal *
        ((dhpsiSpecIdxExact F spec true i.val n d true).toReal -
          (dhpsiSpecIdxExact F spec false i.val n d true).toReal)) =
      ((dhpsiHybridGame F spec (i.val + 1) n d true).toReal -
        (dhpsiHybridGame F spec i.val n d true).toReal) := by
    intro i
    have hinv : (M : ℝ) * (PMF.uniformOfFintype (Fin M) i).toReal = 1 := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, mul_inv_cancel₀ hM]
    rw [← mul_assoc, hinv, one_mul, ← dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact,
      ← dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact, dhpsiSpecUnifiedGame_diff_eq_hybrid]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => (dhpsiHybridGame F spec (k + 1) n d true).toReal -
    (dhpsiHybridGame F spec k n d true).toReal)]
  exact (Finset.sum_range_sub (fun k => (dhpsiHybridGame F spec k n d true).toReal) M).symm

private theorem advantage_setup_hybrid_le (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (M n : ℕ) [NeZero M] :
    Game.advantage ((setup n).bind (dhpsiHybridGame F spec M n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) =
      (M : ℝ≥0) * Game.advantage
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec true i.val n d)
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) := by
  apply NNReal.eq
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, NNReal.coe_natCast,
    ← abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M), ← abs_mul]
  congr 1
  change (((setup n).bind (dhpsiHybridGame F spec M n) true).toReal -
      ((setup n).bind (dhpsiHybridGame F spec 0 n) true).toReal) =
    (M : ℝ) * ((((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
      (((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec false i.val n d) true).toReal)
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc, advantage_hybrid_telescope F spec M n d]

private theorem dhpsiHybridGame_top_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (L n : ℕ) (d : F.Desc)
    (hL : ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d)
        []).support, ∀ ps st₂,
      (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries res.1.1)) res.2).support →
        st₂.length ≤ L) :
    dhpsiHybridGame F spec L n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let (_, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
      let randWords := (spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])
      let keepEntries := hKeep.map fun p =>
        (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2)
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₂)) := by
  dsimp only [dhpsiHybridGame, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨choice, hKeep⟩, st₁⟩ hm₁ => ?_
  refine congrArg (PMF.bind _) (funext fun localExp => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ps, st₂⟩ hm₂ => ?_
  have hro₀ := (dhpsiROInv_runWith F d (dhpsiSpecStage1 F spec n d)
    ⟨by simp, fun _ h => by cases h⟩ hm₁).1
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₀ hm₂
  rw [spec.hrand_canon] at hfst
  have hlen := hL ((choice, hKeep), st₁) hm₁ ps st₂ hm₂
  have hmap : (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ L) =
      PMF.pure ((spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])) := by
    refine (mapM_pmf_congr fun y hy => ?_).trans List.mapM_pure
    rw [← hfst, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hmem : (((), p.1), p.2) ∈ st₂ := hpairs p hp
    have hlt : dhpsiQueryRank st₂ p.1 < L := by
      have hfin : ∃ e ∈ st₂.reverse, e.1.2 == p.1 := ⟨(((), p.1), p.2),
        List.mem_reverse.mpr hmem, beq_self_eq_true _⟩
      exact (List.findIdx_lt_length.mpr hfin).trans_le (by simpa using hlen)
    simp [dhpsiHybridRandWord, hlt]
  rw [hmap, PMF.pure_bind]

private theorem length_dhpsiBlindWord_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (w : List Bool) : (dhpsiBlindWord F d e w).length ≤ dhpsiHashLen F d := by
  unfold dhpsiBlindWord
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    simpa [h, F.smul_encode] using length_encode_le_dhpsiHashLen F d _
  · simpa [h] using length_encode_le_dhpsiHashLen F d 0

private theorem dhpsiExactOracle_preserves_pptInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (vWord : List Bool) (hv : vWord = caller.vWord)
    (req : Unit × List Bool) (st : List DHPSIROEntry)
    (hi : dhpsiPPTOracleInv F caller st = true) (res : List Bool × List DHPSIROEntry)
    (hm : res ∈ (dhpsiExactOracle F caller.groupParameters vWord caller.idx req st).support) :
    dhpsiPPTOracleInv F caller res.2 = true ∧ res.1.length ≤
      dhpsiPPTOracleResources F caller req.2 := by
  rw [dhpsiPPTOracleInv_iff] at hi ⊢
  simp only [dhpsiExactOracle] at hm
  by_cases hf : (st.find? fun e => e.query == req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm
    rcases hm with rfl
    rcases Option.isSome_iff_exists.mp hf with ⟨e, he⟩
    rw [he, Option.getD_some]
    refine ⟨hi, (hi e (List.mem_of_find?_eq_some he)).trans ?_⟩
    dsimp [dhpsiPPTOracleResources]; omega
  · by_cases hat : st.length = caller.idx
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true, PMF.support_pure,
        Set.mem_singleton_iff] at hm
      rcases hm with rfl
      refine ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · rw [hv]; exact Nat.le_max_left _ _
        · exact hi e he'
      · have hmax := le_max_left caller.vWord.length (dhpsiHashLen F caller.groupParameters)
        rw [hv]; dsimp [dhpsiPPTOracleResources]; omega
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false, PMF.support_map,
        Set.mem_image, PMF.mem_support_uniformOfFintype, true_and] at hm
      rcases hm with ⟨t, rfl⟩
      have hlen := (length_encode_le_dhpsiHashLen F caller.groupParameters
        (t • F.generator caller.groupParameters)).trans (le_max_right caller.vWord.length _)
      refine ⟨fun e he => ?_, by dsimp [dhpsiPPTOracleResources]; omega⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact hlen
      · exact hi e he'

private theorem runWith_dhpsiExactOracle_pptInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) {α : Type} (p : FunctionOracleComp Unit α)
    (st : List DHPSIROEntry) (hi : dhpsiPPTOracleInv F caller st = true)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith
      (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx) p st).support) :
    dhpsiPPTOracleInv F caller st' = true :=
  ProbOracleComp.runWith_invariant
    (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx)
    (fun s => dhpsiPPTOracleInv F caller s = true)
    (fun q s hs a s' hres =>
      (dhpsiExactOracle_preserves_pptInv F caller caller.vWord rfl q s hs (a, s') hres).1)
    p st hi r st' hm

private theorem length_dhpsiBuildKeepEntries_le (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (uWord : List Bool) (localExp : ℕ)
    (xs : List (List Bool)) (st : List DHPSIROEntry) (M : ℕ)
    (hi : dhpsiPPTOracleInv F caller st = true)
    (hv : caller.vWord.length ≤ dhpsiHashLen F caller.groupParameters)
    (hxs : xs.length ≤ M) (hxlen : ∀ q ∈ xs, q.length ≤ M) :
    (encDHPSIKeepEntries (dhpsiBuildKeepEntries F caller.groupParameters uWord localExp xs
      st)).length ≤ M * (2 * (2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
        (2 * dhpsiHashLen F caller.groupParameters + 2) + 4) + 2) := by
  unfold encDHPSIKeepEntries
  let E := 2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
    (2 * dhpsiHashLen F caller.groupParameters + 2) + 4
  refine (length_encList_le _ _ (b := E) fun p hp => ?_).trans ?_
  · simp only [dhpsiBuildKeepEntries, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hq_le : q.length ≤ M := hxlen q hq
    have hew : (((st.find? fun e => e.query == q).getD ⟨false, false, q, [], 0⟩).elemWord).length
        ≤ dhpsiHashLen F caller.groupParameters := by
      rcases hf : st.find? fun e => e.query == q with _ | e
      · simp [hf]
      · simp only [hf, Option.getD_some]
        have he := (dhpsiPPTOracleInv_iff F caller st).mp hi e (List.mem_of_find?_eq_some hf)
        exact he.trans (max_le hv le_rfl)
    have hb1 := length_dhpsiBlindWord_le F caller.groupParameters
      ((st.find? fun e => e.query == q).getD ⟨false, false, q, [], 0⟩).scalar uWord
    have hb2 := length_dhpsiBlindWord_le F caller.groupParameters
      (localExp * ((st.find? fun e => e.query == q).getD ⟨false, false, q, [], 0⟩).scalar) uWord
    dsimp [E]; enc_len
  · have hlen : (dhpsiBuildKeepEntries F caller.groupParameters uWord localExp xs st).length ≤
        M := by simp [dhpsiBuildKeepEntries, hxs]
    exact (Nat.mul_le_mul_right (2 * E + 1) hlen).trans (Nat.mul_le_mul_left M (by omega))

private theorem length_mem_dhpsiExactRandWord_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u w : F.Carrier d) (st : List DHPSIROEntry) (y r : List Bool)
    (hm : r ∈ (dhpsiExactRandWord F d u w st y).support) : r.length ≤ dhpsiHashLen F d := by
  dsimp only [dhpsiExactRandWord] at hm
  split_ifs at hm
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm
    exact length_encode_le_dhpsiHashLen F d _
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm
    exact length_encode_le_dhpsiHashLen F d _
  · simp only [PMF.support_map, Set.mem_image, PMF.mem_support_uniformOfFintype, true_and] at hm
    rcases hm with ⟨s, rfl⟩; exact length_encode_le_dhpsiHashLen F d _
  · simp only [PMF.support_map, Set.mem_image, PMF.mem_support_uniformOfFintype, true_and] at hm
    rcases hm with ⟨s, rfl⟩; exact length_encode_le_dhpsiHashLen F d _

private theorem length_mem_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys rws : List (List Bool)) (hm : rws ∈ (ys.mapM (dhpsiExactRandWord F d u w st)).support) :
    rws.length = ys.length ∧ ∀ x ∈ rws, x.length ≤ dhpsiHashLen F d := by
  induction ys generalizing rws with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, PMF.support_pure, Set.mem_singleton_iff] at hm
    subst hm; simp
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure, PMF.support_bind, Set.mem_iUnion,
      PMF.support_pure, Set.mem_singleton_iff] at hm
    rcases hm with ⟨a, ha, rws', hrws', rfl⟩
    obtain ⟨hlen, hall⟩ := ih rws' hrws'
    refine ⟨by simp [hlen], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact length_mem_dhpsiExactRandWord_le F d u w st y _ ha
    · exact hall x hx'

private theorem mem_support_runWith_dhpsiSpecStage1 {F : DecodablePrimeOrderGroupFamily}
    {V : Type} {spec : DHPSIHybridSpec F V} {State : Type}
    (o : Unit × List Bool → StateT State PMF (List Bool)) {n : ℕ} {d : F.Desc}
    (s : State) {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)} {s₁ : State}
    (hm : ((choice, hKeep), s₁) ∈
      (ProbOracleComp.runWith o (dhpsiSpecStage1 F spec n d) s).support) :
    ∃ s₀, (choice, s₀) ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support := by
  simp only [dhpsiSpecStage1, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hm
  rcases hm with ⟨⟨ch, s₀⟩, hm₀, _, _, ⟨rfl, -⟩, -⟩
  exact ⟨s₀, hm₀⟩

private theorem dhpsiSpecStage3_advantage_le (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ)
    (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry) {q_g : ℕ}
    (hi₁ : dhpsiPPTOracleInv F ⟨n, d, F.encode d v, idx⟩ st₁ = true)
    (hg_bound : ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
      ∀ randWords ∈ ((spec.randQueries choice).mapM
        (dhpsiExactRandWord F d u w st₂.2)).support,
      (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
        dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
        randWords⟩)).IsQueryBounded q_g) :
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries choice) st₁
    Game.advantage
      ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
          fun (_, st₂) =>
            ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind
              fun randWords =>
                let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
                let st₂' := if dhpsiPPTOracleInv F caller st₂ then st₂ else []
                (ProbComp.eval (((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run
                  st₂')).map Prod.fst)
      ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
          fun (_, st₂) =>
            ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind
              fun randWords =>
                let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
                (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
                  (spec.env.guess gIn) st₂).map Prod.fst) ≤ (q_g : ℝ≥0) / 2 ^ n := by
  intro caller keepEntries
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨ps, st₂⟩ hm₂ => ?_
  have hi₂ := runWith_dhpsiExactOracle_pptInv F caller _ st₁ hi₁ hm₂
  refine Game.advantage_bind_le_of_support _ _ _ fun randWords hrw => ?_
  have hmap : ∀ (m : PMF (Bool × List DHPSIROEntry)),
      m.map Prod.fst = m.bind fun res => PMF.pure res.1 := fun _ => rfl
  simp only [hi₂, ↓reduceIte, hmap]
  exact advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _
    (hg_bound (ps, st₂) hm₂ randWords hrw) st₂ fun res => PMF.pure res.1

private theorem dhpsiSpecAfterStage1_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (idx : ℕ) (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry)
    {q_c q_g : ℕ} (hi₁ : dhpsiPPTOracleInv F ⟨n, d, F.encode d v, idx⟩ st₁ = true)
    (hrc : (spec.randQueries choice).length ≤ q_c)
    (hg_bound : ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
      ∀ randWords ∈ ((spec.randQueries choice).mapM
        (dhpsiExactRandWord F d u w st₂.2)).support,
      (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
        dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
        randWords⟩)).IsQueryBounded q_g) :
    Game.advantage
      (ProbComp.eval (dhpsiSpecAfterStage1 F spec
        ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩))
      (if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
            fun (_, st₂) =>
              ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind
                fun randWords =>
                  let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
                    (spec.keepQueries choice) st₁
                  let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
                  (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
                    (spec.env.guess gIn) st₂).map Prod.fst) ≤
      (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  dsimp only [dhpsiSpecAfterStage1]
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · simp [hkeep]
  · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, hi₁, ProbComp.eval_bind,
      ProbComp.eval_pure]
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries choice) st₁
    let K_mid1 := fun res : List (List Bool × List Bool) × List DHPSIROEntry =>
      (ProbComp.eval ((spec.randQueries choice).mapM
        (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) res.2))).bind fun randWords =>
          let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
          (ProbComp.eval (((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run
            (if dhpsiPPTOracleInv F caller res.2 then res.2 else []))).map Prod.fst
    let K_mid2 := fun st₂ : List DHPSIROEntry =>
      ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind fun randWords =>
        let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
        (ProbComp.eval (((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run
          (if dhpsiPPTOracleInv F caller st₂ then st₂ else []))).map Prod.fst
    have h1 : Game.advantage
        ((ProbComp.eval (((dhpsiQueryHashes (dhpsiHashLen F d)
          (spec.randQueries choice)).runState (dhpsiPPTOracle F caller)).run st₁)).bind K_mid1)
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind K_mid1) ≤
        (q_c : ℝ≥0) / 2 ^ n := by
      have hqb := dhpsiQueryHashes_isQueryBounded (dhpsiHashLen F d) (spec.randQueries choice)
      rw [spec.hrand_canon] at hqb
      refine (advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _ hqb st₁
        K_mid1).trans ?_
      gcongr
    have h2 : Game.advantage
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind K_mid1)
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
            (fun res => K_mid2 res.2)) ≤ (q_c : ℝ≥0) / 2 ^ n := by
      refine Game.advantage_bind_le_nnreal _ _ _ fun ⟨_, st₂⟩ => ?_
      refine (advantage_bind_dhpsiExactRandWords_le F n d u w st₂ _ _).trans ?_
      gcongr
    have h3 := dhpsiSpecStage3_advantage_le F spec n d u v w idx choice localExp st₁ hi₁ hg_bound
    refine ((Game.advantage_triangle _ _ _).trans (add_le_add h1
      ((Game.advantage_triangle _ _ _).trans (add_le_add h2 h3)))).trans_eq ?_
    simp only [add_div, add_assoc]

private theorem dhpsiSpecToDDH_triple_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) (n : ℕ) [NeZero (Q n)] (d : F.Desc)
    (u v w : F.Carrier d) {q1 q_c q_g : ℕ}
    (hq1 : (dhpsiSpecStage1 F spec n d).IsQueryBounded q1)
    (hchoice : ∀ (idx : ℕ) (choice : DHPSIChoice) (hK : List (List Bool × List Bool))
      (st₁ : List DHPSIROEntry), ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
        (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
        (spec.randQueries choice).length ≤ q_c)
    (hg_bound : ∀ (idx : ℕ) (choice : DHPSIChoice) (hK : List (List Bool × List Bool))
      (st₁ : List DHPSIROEntry), ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
        (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
      ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
      ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
      ∀ randWords ∈ ((spec.randQueries choice).mapM
        (dhpsiExactRandWord F d u w st₂.2)).support,
      (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
        dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
        randWords⟩)).IsQueryBounded q_g) :
    let exactAt := fun idx : ℕ =>
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiSpecStage1 F spec n d) []).bind fun ((choice, _), st₁) =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
            if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
              (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
                (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
                  fun (_, st₂) =>
                    ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind
                      fun randWords =>
                        let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
                          (spec.keepQueries choice) st₁
                        let gIn := spec.buildGuessInput
                          ⟨n, d, choice, localExp, keepEntries, randWords⟩
                        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
                          (spec.env.guess gIn) st₂).map Prod.fst
    Game.advantage (ProbComp.eval (dhpsiSpecToDDH F spec Q n d u v w))
        ((PMF.uniformOfFintype (Fin (Q n))).bind fun i => exactAt i.val) ≤
      (1 + q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  intro exactAt
  dsimp only [dhpsiSpecToDDH]
  rw [ProbComp.eval_bind]
  have hidx := advantage_bind_sampleModIndex_fin_le n (Q n) fun idx =>
    ProbComp.eval do
      let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
      let ((choice, _), st₁) ←
        ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
      let localExp ← F.sampleNonzeroExp n d
      dhpsiSpecAfterStage1 F spec
        ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩
  have hfin : Game.advantage
      ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        ProbComp.eval do
          let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, i.val⟩
          let ((choice, _), st₁) ←
            ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
          let localExp ← F.sampleNonzeroExp n d
          dhpsiSpecAfterStage1 F spec
            ⟨n, d, F.encode d u, F.encode d v, F.encode d w, i.val, choice, localExp, st₁⟩)
      ((PMF.uniformOfFintype (Fin (Q n))).bind fun i => exactAt i.val) ≤
      (q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun i => ?_
    simp only [ProbComp.eval_bind]
    have hs1 := advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) i.val
      (dhpsiSpecStage1 F spec n d) hq1 [] fun res =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
          ProbComp.eval (dhpsiSpecAfterStage1 F spec ⟨n, d, F.encode d u, F.encode d v,
            F.encode d w, i.val, res.1.1, localExp, res.2⟩)
    have hafter : Game.advantage
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) i.val)
          (dhpsiSpecStage1 F spec n d) []).bind fun res =>
            (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
              ProbComp.eval (dhpsiSpecAfterStage1 F spec ⟨n, d, F.encode d u, F.encode d v,
                F.encode d w, i.val, res.1.1, localExp, res.2⟩))
        (exactAt i.val) ≤ (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
      refine Game.advantage_bind_le_of_support _ _ _ fun ⟨⟨choice, hK⟩, st₁⟩ hm₁ => ?_
      have hi₁ := runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, i.val⟩ _ [] rfl hm₁
      refine Game.advantage_bind_le_of_support _ _ _ fun localExp hloc => ?_
      exact dhpsiSpecAfterStage1_advantage_le F spec n d u v w i.val choice localExp st₁ hi₁
        (hchoice i.val choice hK st₁ hm₁) (hg_bound i.val choice hK st₁ hm₁ localExp hloc)
    refine ((Game.advantage_triangle _ _ _).trans (add_le_add hs1 hafter)).trans_eq ?_
    simp only [add_div, add_assoc]
  refine ((Game.advantage_triangle _ _ _).trans (add_le_add hidx hfin)).trans_eq ?_
  simp only [add_div, add_assoc]

private theorem computableInPolyTime_dhpsiPoly (c₁ k₁ c₂ k₂ c_d k_d : ℕ) :
    ComputableInPolyTime (fun n => c₁ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₁ +
      c₂ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₂ + 1) encUnary encUnary := by
  have hin := ComputableInPolyTime.id' (encIn := encUnary)
  have hD : ComputableInPolyTime (fun n => c_d * (n + 1) ^ k_d) encUnary encUnary :=
    (ComputableInPolyTime.const (encOut := encUnary) c_d).unary_mul'
      ((ComputableInPolyTime.unary_pow k_d).comp
        (hin.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)))
  have hLin := (((ComputableInPolyTime.const (encOut := encUnary) 2).unary_mul' hin).unary_add'
    (ComputableInPolyTime.const (encOut := encUnary) 2)).unary_add' hD
  have hBase := hLin.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hp1 := (ComputableInPolyTime.const (encOut := encUnary) c₁).unary_mul'
    ((ComputableInPolyTime.unary_pow k₁).comp hBase)
  have hp2 := (ComputableInPolyTime.const (encOut := encUnary) c₂).unary_mul'
    ((ComputableInPolyTime.unary_pow k₂).comp hBase)
  exact (hp1.unary_add' hp2).unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)

private theorem dhpsiSpec_poly_bounds (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ Q q1 q_c q_g : ℕ → ℕ,
      (∀ n, 1 ≤ Q n) ∧ ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded q1 ∧
      PolynomiallyBounded q_c ∧ PolynomiallyBounded q_g ∧
      (∀ n, ∀ d ∈ (setup n).support, (dhpsiSpecStage1 F spec n d).IsQueryBounded (q1 n)) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
        (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (choice : DHPSIChoice) (hK : List (List Bool × List Bool)),
        ((choice, hK), s') ∈ (ProbOracleComp.runWith o (dhpsiSpecStage1 F spec n d) s).support →
          (spec.randQueries choice).length ≤ q_c n) ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d)
          []).support, ∀ ps st₂,
        (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries res.1.1)) res.2).support →
          st₂.length ≤ Q n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ (u v w : F.Carrier d) (idx : ℕ)
        (choice : DHPSIChoice) (hK : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry),
        ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
          (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
        ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
        ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
        ∀ randWords ∈ ((spec.randQueries choice).mapM
          (dhpsiExactRandWord F d u w st₂.2)).support,
        (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
          dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
          randWords⟩)).IsQueryBounded (q_g n)) := by
  obtain ⟨c_d, k_d, hd_bound⟩ := hdesc
  obtain ⟨c₁, k₁, hqb1⟩ := (isOraclePPTOn_dhpsiSpecStage1 F spec).query_bounds
  obtain ⟨c_c, k_c, hlen_c⟩ := Probability.IsOraclePPTOn.length_le spec.henv.1
  obtain ⟨c_k, k_k, hlen_k⟩ := spec.hkeep_poly.isPPTOn.length_le
  obtain ⟨c_l, k_l, hlen_l⟩ :=
    (F.isPPTOn_sampleNonzeroExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)).length_le
  obtain ⟨c_b, k_b, hlen_b⟩ := spec.hbuild_poly.isPPTOn.length_le
  obtain ⟨c_g, k_g, hqg⟩ := spec.henv.2.query_bounds
  let D_max (n : ℕ) := c_d * (n + 1) ^ k_d
  let L_in (n : ℕ) := 2 * n + 2 + D_max n
  let q1 (n : ℕ) := c₁ * (L_in n + 1) ^ k₁
  let L_c (n : ℕ) := c_c * (L_in n + 1) ^ k_c
  let Q (n : ℕ) := q1 n + L_c n + 1
  let L_k (n : ℕ) := L_c n + c_k * (L_c n + 1) ^ k_k
  let H_max (n : ℕ) := F.exists_length_encode_le.choose *
    (D_max n + 1) ^ F.exists_length_encode_le.choose_spec.choose
  let B_max (n : ℕ) := 64 * (n + D_max n + L_c n + c_l * (L_in n + 1) ^ k_l +
    L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) +
    L_c n * (2 * H_max n + 1) + 1)
  let q_g (n : ℕ) := c_g * (c_b * (B_max n + 1) ^ k_b + 1) ^ k_g
  have hLin_le : ∀ n, ∀ d ∈ (setup n).support,
      (encDHPSISetupInput F.encDesc (n, d)).length ≤ L_in n := fun n d hd => by
    have := hd_bound n d hd; dsimp [encDHPSISetupInput, L_in, D_max]; enc_len
  have hq1_bound : ∀ n, ∀ d ∈ (setup n).support,
      (dhpsiSpecStage1 F spec n d).IsQueryBounded (q1 n) := fun n d hd => (hqb1 (n, d)).1.mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hLin_le n d hd) 1) _))
  have hc_bound : ∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
      (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (choice : DHPSIChoice) (hK : List (List Bool × List Bool)),
      ((choice, hK), s') ∈ (ProbOracleComp.runWith o (dhpsiSpecStage1 F spec n d) s).support →
        (encDHPSIChoice choice).length ≤ L_c n := fun n d hd _ o s _ ch _ hm =>
    (hlen_c (n, d) _ o s (mem_support_runWith_dhpsiSpecStage1 o s hm).choose ch
      (mem_support_runWith_dhpsiSpecStage1 o s hm).choose_spec).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hLin_le n d hd) 1) _))
  refine ⟨Q, q1, L_c, q_g, fun n => by dsimp [Q]; omega,
    computableInPolyTime_dhpsiPoly c₁ k₁ c_c k_c c_d k_d,
    by dsimp [Q, q1, L_c, L_in, D_max]; fun_prop, by dsimp [q1, L_in, D_max]; fun_prop,
    by dsimp [L_c, L_in, D_max]; fun_prop,
    by dsimp [q_g, B_max, H_max, L_k, L_c, L_in, D_max]; fun_prop,
    hq1_bound, fun n d hd _ o s _ ch _ hm =>
      (spec.hrand_len ch).trans (hc_bound n d hd o s _ ch _ hm),
    fun n d hd ⟨⟨ch, _⟩, st₁⟩ hm₁ _ st₂ hm₂ => by
      have h1 := (memoize_cache_bounds_prob _ _ (fun _ => 0) (q1 n) 0
        (hq1_bound n d hd) (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _)
        [] st₁ _ hm₁).1
      have h2 := (memoize_cache_bounds_prob _ _ (fun _ => 0) _ 0
        (spec.hrand_canon ch ▸ dhpsiQueryHashes_isQueryBounded (dhpsiHashLen F d)
          (spec.randQueries ch))
        (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _)
        st₁ st₂ _ hm₂).1
      have h3 := (spec.hrand_len ch).trans (hc_bound n d hd _ [] st₁ ch _ hm₁)
      change st₁.length ≤ 0 + q1 n at h1; dsimp [Q]; omega,
    fun n d hd u v w idx ch hK st₁ hm₁ localExp hloc st₂ _ randWords hrw => by
      have hLin := hLin_le n d hd
      have hdl := hd_bound n d hd
      have hch := hc_bound n d hd _ [] st₁ ch hK hm₁
      have hhl := Nat.mul_le_mul_left F.exists_length_encode_le.choose (Nat.pow_le_pow_left
        (Nat.add_le_add_right hdl 1) F.exists_length_encode_le.choose_spec.choose)
      obtain ⟨hrw_len, hrw_all⟩ := length_mem_dhpsiExactRandWords_le F d u w st₂.2 _ randWords hrw
      have hkeep_len : (encList encBits (spec.keepQueries ch)).length ≤ L_k n :=
        (hlen_k ch _ (by simp [ProbComp.eval_pure])).trans ((Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.add_le_add_right hch 1) _)).trans (Nat.le_add_left _ _))
      have hk_ent : (encDHPSIKeepEntries (dhpsiBuildKeepEntries F d (F.encode d u) localExp
          (spec.keepQueries ch) st₁)).length ≤
          L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) :=
        (length_dhpsiBuildKeepEntries_le F ⟨n, d, F.encode d v, idx⟩ (F.encode d u)
          localExp (spec.keepQueries ch) st₁ (L_k n)
          (runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, idx⟩ _ [] rfl hm₁)
          (length_encode_le_dhpsiHashLen F d v)
          (((spec.hkeep_len ch).trans hch).trans (Nat.le_add_right _ _))
          (fun q hq => (SizedListEncoding.length_elem_le (encA := encBits)
            (spec.keepQueries ch) q hq).trans hkeep_len)).trans
          (Nat.mul_le_mul_left _ (by
            have hhl' : dhpsiHashLen F d ≤ H_max n := hhl
            dsimp only; omega))
      have hloc_le := (hlen_l (n, d) localExp hloc).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLin 1) _))
      have hrw_le := (length_encList_le encBits randWords fun x hx =>
        (hrw_all x hx).trans hhl).trans
        (Nat.mul_le_mul_right _ (hrw_len.symm ▸ (spec.hrand_len ch).trans hch))
      let bin : DHPSIBuildInput F.Desc := ⟨n, d, ch, localExp,
        dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries ch) st₁, randWords⟩
      have hbuild_in : (encDHPSIBuildInput F.Desc F.encDesc bin).length ≤ B_max n := by
        rw [encDHPSIBuildInput_apply]; dsimp only [bin, B_max, D_max, L_k, L_c, L_in, H_max] at *
        enc_len
      have hg_in := (hlen_b bin (spec.buildGuessInput bin) (by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hbuild_in 1) _))
      exact (hqg (spec.buildGuessInput bin)).1.mono (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right hg_in 1) _))⟩

private noncomputable def dhpsiSpecIdxTripleGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ) :
    Game :=
  (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
    (dhpsiSpecStage1 F spec n d) []).bind fun ((choice, _), st₁) =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
        if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false else
          (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
            (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
            fun (_, st₂) =>
              ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind
                fun randWords =>
                  let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
                    (spec.keepQueries choice) st₁
                  let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
                  (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
                    (spec.env.guess gIn) st₂).map Prod.fst

private theorem advantage_ddhGame_dhpsiSpecToDDH_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (Q q1 q_c q_g : ℕ → ℕ)
    (isReal : Bool) (n : ℕ) [NeZero (Q n)]
    (hq1 : ∀ d ∈ (setup n).support, (dhpsiSpecStage1 F spec n d).IsQueryBounded (q1 n))
    (hqc : ∀ d ∈ (setup n).support, ∀ (_u v : F.Carrier d) (idx : ℕ) (choice : DHPSIChoice)
      (hK : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry),
      ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
        (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
        (spec.randQueries choice).length ≤ q_c n)
    (hg_bound : ∀ d ∈ (setup n).support, ∀ (u v w : F.Carrier d) (idx : ℕ)
      (choice : DHPSIChoice) (hK : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry),
      ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
        (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
      ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
      ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
      ∀ randWords ∈ ((spec.randQueries choice).mapM
        (dhpsiExactRandWord F d u w st₂.2)).support,
      (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
        dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
        randWords⟩)).IsQueryBounded (q_g n)) :
    Game.advantage
      (if isReal then F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n
        else F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n)
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec isReal i.val n d) ≤
      (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n := by
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup, ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [Game.advantage_comm]
    refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
    have hcomm : ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
              (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
                dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
                  (c • F.generator d) i.val := by
      simp only [dhpsiSpecIdxExact, dhpsiSpecIdxTripleGame, Bind.bind, Pure.pure,
        Bool.false_eq_true, ↓reduceIte]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      rw [PMF.bind_comm]
    rw [hcomm, Game.advantage_comm]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a =>
      Game.advantage_bind_le_nnreal _ _ _ fun b =>
        Game.advantage_bind_le_nnreal _ _ _ fun c => ?_
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d (a • F.generator d) (b • F.generator d)
      (c • F.generator d) (hq1 d hd) (fun idx => hqc d hd (a • F.generator d)
        (b • F.generator d) idx) (fun idx => hg_bound d hd (a • F.generator d)
          (b • F.generator d) (c • F.generator d) idx)
  · simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, ddhRealExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
    have hcomm : ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
          dhpsiSpecIdxExact F spec true i.val n d) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
              dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
                ((a * b) • F.generator d) i.val := by
      simp only [dhpsiSpecIdxExact, dhpsiSpecIdxTripleGame, Bind.bind, Pure.pure, ↓reduceIte,
        PMF.pure_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      rw [PMF.bind_comm]
    rw [hcomm]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a =>
      Game.advantage_bind_le_nnreal _ _ _ fun b => ?_
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d (a • F.generator d) (b • F.generator d)
      ((a * b) • F.generator d) (hq1 d hd) (fun idx => hqc d hd (a • F.generator d)
        (b • F.generator d) idx) (fun idx => hg_bound d hd (a • F.generator d)
          (b • F.generator d) ((a * b) • F.generator d) idx)

private theorem negligible_advantage_dhpsiHybrid_of_DDH (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (spec : DHPSIHybridSpec F V) :
    ∃ Q : ℕ → ℕ, (∀ n, 1 ≤ Q n) ∧ PolynomiallyBounded Q ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d)
          []).support, ∀ ps st₂,
        (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries res.1.1)) res.2).support →
          st₂.length ≤ Q n) ∧
      Negligible fun n => Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) := by
  obtain ⟨Q, q1, q_c, q_g, hQ_pos, hQ_comp, hQ_poly, hq1_poly, hqc_poly, hqg_poly,
    hq1, hqc, hL, hqg⟩ := dhpsiSpec_poly_bounds F spec hdesc
  refine ⟨Q, hQ_pos, hQ_poly, hL, ?_⟩
  have hddh := hDDH (dhpsiSpecToDDH F spec Q) (isPPT_dhpsiSpecToDDH F spec hQ_comp)
  have hle : ∀ n, Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
      ((setup n).bind (dhpsiHybridGame F spec 0 n)) ≤
      (Q n : ℝ≥0) * (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup
        (dhpsiSpecToDDH F spec Q) n) (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (dhpsiSpecToDDH F spec Q) n) +
        (2 * (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n)) := by
    intro n
    have : NeZero (Q n) := ⟨by have := hQ_pos n; omega⟩
    rw [advantage_setup_hybrid_le]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0) ≤ _)
    have hR := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g true n
      (hq1 n) (fun d hd _ v _ choice hK st₁ hm => hqc n d hd _ _ _ choice hK hm)
      (fun d hd => hqg n d hd)
    have hF := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g false n
      (hq1 n) (fun d hd _ v _ choice hK st₁ hm => hqc n d hd _ _ _ choice hK hm)
      (fun d hd => hqg n d hd)
    have ht1 := Game.advantage_triangle
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d)
      (F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n)
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec false i.val n d)
    have ht2 := Game.advantage_triangle
      (F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n)
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec false i.val n d)
    simp only [↓reduceIte, Bool.false_eq_true] at hR hF
    rw [Game.advantage_comm (F.toPrimeOrderGroupFamily.ddhRealGame setup _ n)] at hR
    refine (ht1.trans (add_le_add hR (ht2.trans (add_le_add le_rfl hF)))).trans_eq (by ring)
  negligible using hle

section BridgeHelpers

private theorem runWith_freeMPure {Query : Type} {spec : Query → Type} {State : Type}
    {α : Type} (oracle : (q : Query) → State → PMF (spec q × State)) (a : α) (s : State) :
    ProbOracleComp.runWith oracle (PFunctor.FreeM.pure a) s = PMF.pure (a, s) :=
  OracleComp.runWith_pure _ _ _

private theorem dhpsiBlindWord_mul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e₁ e₂ : ℕ) (w : List Bool) :
    dhpsiBlindWord F d e₁ (dhpsiBlindWord F d e₂ w) = dhpsiBlindWord F d (e₁ * e₂) w := by
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    simp only [dhpsiBlindWord_encode, smul_smul]
    push_cast; rfl
  · simp [dhpsiBlindWord, h, F.smul_encode]

private theorem negligible_expected_inv_order_mul (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {C : ℕ → ℕ} (hC : PolynomiallyBounded C) :
    Negligible fun n => (C n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hC

private theorem choose_two_le_sq (k : ℕ) : k.choose 2 ≤ k * k := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))

private theorem pmf_bind_snd {α β γ : Type} (μ : PMF (α × β)) (k : β → PMF γ) :
    (μ.bind fun p => k p.2) = (μ.map Prod.snd).bind k := by
  simp [PMF.bind_map, Function.comp_def]

private theorem list_mapM_const_eq_iid {α β : Type} (xs : List α) (μ : PMF β) :
    xs.mapM (fun _ => μ) = (PMF.iid μ xs.length).map List.ofFn := by
  induction xs with
  | nil => simp [PMF.iid, Pure.pure]
  | cons x xs ih =>
    simp only [List.mapM_cons, List.length_cons, PMF.iid, Bind.bind, Pure.pure, ih,
      PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind μ) (funext fun b => ?_)
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1; funext x
    simp [Function.comp_def, List.ofFn_succ]

private theorem dhpsiCanonWords_append_left (xs ys : List (List Bool)) :
    dhpsiCanonWords (dhpsiCanonWords xs ++ ys) = dhpsiCanonWords (xs ++ ys) := by
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext z; simp

private theorem dhpsiCanonInter_comm (xs ys : List (List Bool)) :
    dhpsiCanonInter xs ys = dhpsiCanonInter ys xs := by
  unfold dhpsiCanonInter
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext x; simp; tauto

private theorem dhpsiCanonDiff_length_le (xs ys : List (List Bool)) :
    (dhpsiCanonDiff xs ys).length ≤ xs.length := by
  unfold dhpsiCanonDiff
  exact (length_dhpsiCanonWords_le _).trans (List.length_filter_le _ _)

private theorem dhpsiCanonDiff_eq_filter (keep xs : List (List Bool)) :
    dhpsiCanonDiff (dhpsiCanonWords xs) keep =
      (dhpsiCanonWords xs).filter fun x => !decide (x ∈ keep) := by
  have hp₁ := pairwise_dhpsiCanonDiff (dhpsiCanonWords xs) keep
  have hp₂ := (pairwise_dhpsiCanonWords xs).filter fun x => !decide (x ∈ keep)
  exact (List.perm_of_nodup_nodup_toFinset_eq (hp₁.imp fun h => h.ne) (hp₂.imp fun h => h.ne)
    (Finset.ext fun z => by simp [mem_dhpsiCanonDiff])).eq_of_pairwise'
    (hp₁.imp fun h => h.le) (hp₂.imp fun h => h.le)

private theorem dhpsiPrefixComp_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice)
    (hchoose : IsOraclePPTOn (encDHPSISetupInput F.encDesc) encDHPSIChoice
      fun p => choose p.1 p.2)
    (includeB : Bool) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
      ∀ n, ∀ d ∈ (setup n).support,
        (dhpsiPrefixComp F choose includeB n d).IsQueryBounded (q n) := by
  have hppt : IsOraclePPTOn (encDHPSISetupInput F.encDesc)
      (encProd encDHPSIChoice (encProd encDHPSIHashPairs encDHPSIHashPairs))
      (fun p => dhpsiPrefixComp F choose includeB p.1 p.2) := by
    unfold dhpsiPrefixComp
    refine hchoose.bind_with ?_
    have h1 := ComputableInPolyTime.id'
      (encIn := encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice)
    have hA := isOraclePPTOn_dhpsiQueryHashes
      (computableInPolyTime_dhpsiHashLen F h1.fst'.snd')
      (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_clientSet_polyTime h1.snd'))
    refine hA.bind_with ?_
    have h2 := ComputableInPolyTime.id' (encIn := encProd
      (encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice) encDHPSIHashPairs)
    cases includeB <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact (h2.fst'.snd'.prod (h2.snd'.prod (ComputableInPolyTime.const []))).isOraclePPTOn
    · have hB := isOraclePPTOn_dhpsiQueryHashes
        (computableInPolyTime_dhpsiHashLen F h2.fst'.fst'.snd')
        (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_serverSet_polyTime h2.fst'.snd'))
      refine hB.bind_with ?_
      have h3 := ComputableInPolyTime.id' (encIn := encProd (encProd
        (encProd (encDHPSISetupInput F.encDesc) encDHPSIChoice) encDHPSIHashPairs)
        encDHPSIHashPairs)
      exact (h3.fst'.fst'.snd'.prod (h3.fst'.snd'.prod h3.snd')).isOraclePPTOn
  obtain ⟨c, k, hqb⟩ := hppt.query_bounds
  obtain ⟨c_d, k_d, hd_b⟩ := hdesc
  let q (n : ℕ) := c * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k
  refine ⟨q, by dsimp [q]; fun_prop, fun n d hd => ?_⟩
  have hlin : (encDHPSISetupInput F.encDesc (n, d)).length ≤
      2 * n + 2 + c_d * (n + 1) ^ k_d := by
    have := hd_b n d hd; dsimp [encDHPSISetupInput]; enc_len
  exact (hqb (n, d)).1.mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hlin 1) _))

private theorem dhpsiHybridGame_bot_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec 0 n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let randWords ← (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun s => F.encode d (s • F.generator d)) (spec.randQueries choice).length).map
          List.ofFn
      let keepEntries := hKeep.map fun p =>
        (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2)
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₁)) := by
  dsimp only [dhpsiHybridGame, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨⟨choice, hKeep⟩, st₁⟩ => ?_)
  refine congrArg (PMF.bind _) (funext fun localExp => ?_)
  let μ := (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)
  have hmap : ∀ st₂, (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ 0) =
      (PMF.iid μ (spec.randQueries choice).length).map List.ofFn := fun st₂ => by
    have heq : dhpsiHybridRandWord F d a st₂ 0 = fun _ => μ :=
      funext fun y => by simp [dhpsiHybridRandWord, μ]
    rw [heq, list_mapM_const_eq_iid]
  conv_lhs =>
    arg 2; ext p
    rw [hmap p.2]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun randWords => ?_)
  exact RandomOracle.runWith_memoize_discard_prog _
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) _ st₁

private theorem runWith_dhpsiServerRound2Word_bind (F : DecodablePrimeOrderGroupFamily)
    (limit : ℕ) (d : F.Desc) (β : ℕ) (msg₁ B : List (List Bool))
    {Store : Type} (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store)
    {γ : Type} (k : DHPSIServerResponseWord × Store → PMF γ) :
    (ProbOracleComp.runWith oracle (dhpsiServerRound2Word F limit d β msg₁ B) s).bind k =
      (ProbOracleComp.runWith oracle (dhpsiQueryHashes limit B) s).bind fun p =>
        k (⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (p.1.map Prod.snd)⟩, p.2) :=
  runWith_dhpsiServerRound2Word_eq F limit d β msg₁ B oracle s fun r s' => k (r, s')

private theorem runWith_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) {γ : Type}
    (k : (DHPSIChoice × List (List Bool × List Bool)) ×
      List ((Unit × List Bool) × List Bool) → PMF γ) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) s).bind k =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.choose n d) s).bind fun p =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries p.1)) p.2).bind fun q =>
          k ((p.1, q.1), q.2) := by
  simp only [dhpsiSpecStage1, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]

private theorem dhpsiCanonWords_dhpsiCanonInter (xs ys : List (List Bool)) :
    dhpsiCanonWords (dhpsiCanonInter xs ys) = dhpsiCanonInter xs ys := by
  unfold dhpsiCanonInter; exact dhpsiCanonWords_idem _

private theorem memoize_bind_comm_lookup {Query Digest γ : Type} [BEq Query] [LawfulBEq Query]
    (ν : Query → PMF Digest) (q₁ q₂ : Query) (c : List (Query × Digest))
    (k : List (Query × Digest) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((memoize ν q₁ c).bind fun r => (memoize ν q₂ r.2).bind fun s => k s.2) =
      ((memoize ν q₂ c).bind fun r => (memoize ν q₁ r.2).bind fun s => k s.2) := by
  by_cases h12 : q₁ = q₂
  · subst h12; rfl
  · have h21 : q₂ ≠ q₁ := fun h => h12 h.symm
    rcases h₁ : c.lookup q₁ with _ | v₁ <;> rcases h₂ : c.lookup q₂ with _ | v₂
    · have ha : ∀ v, ((q₁, v) :: c).lookup q₂ = none :=
        fun v => by rw [List.lookup_cons_of_ne h21, h₂]
      have hb : ∀ w, ((q₂, w) :: c).lookup q₁ = none :=
        fun w => by rw [List.lookup_cons_of_ne h12, h₁]
      simp only [memoize_bind_of_none ν h₁, memoize_bind_of_none ν h₂]
      have hL : (fun v => (memoize ν q₂ ((q₁, v) :: c)).bind fun s => k s.2) =
          fun v => (ν q₂).bind fun w => k ((q₂, w) :: (q₁, v) :: c) :=
        funext fun v => memoize_bind_of_none ν (ha v) (fun s => k s.2)
      have hR : (fun w => (memoize ν q₁ ((q₂, w) :: c)).bind fun s => k s.2) =
          fun w => (ν q₁).bind fun v => k ((q₁, v) :: (q₂, w) :: c) :=
        funext fun w => memoize_bind_of_none ν (hb w) (fun s => k s.2)
      rw [hL, hR, PMF.bind_comm]
      exact congrArg (PMF.bind (ν q₂)) (funext fun w =>
        congrArg (PMF.bind (ν q₁)) (funext fun v => hk _ _ (lookup_cons_cons_comm h12 w v c)))
    · simp only [memoize_bind_of_none ν h₁, memoize_bind_of_some ν h₂]
      exact congrArg (PMF.bind (ν q₁)) (funext fun v =>
        memoize_bind_of_some ν (by rw [List.lookup_cons_of_ne h21, h₂]) (fun s => k s.2))
    · simp only [memoize_bind_of_some ν h₁, memoize_bind_of_none ν h₂]
      exact congrArg (PMF.bind (ν q₂)) (funext fun w =>
        (memoize_bind_of_some ν (by rw [List.lookup_cons_of_ne h12, h₁]) (fun s => k s.2)).symm)
    · simp [memoize_bind_of_some ν h₁, memoize_bind_of_some ν h₂]

private theorem runWith_dhpsiROOracle_queryOne_comm_list (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (q : Unit × List Bool) (l : List (List Bool))
    (c : List ((Unit × List Bool) × List Bool)) {γ : Type}
    (k : List ((Unit × List Bool) × List Bool) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((dhpsiROOracle F d q c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (l.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) r.2).bind fun s => k s.2) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d)
          (l.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) c).bind fun s =>
        (dhpsiROOracle F d q s.2).bind fun r => k r.2) := by
  induction l generalizing c with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons y ys ih =>
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_apply, Prod.map, id_def, PMF.pure_bind]
    have hcongr : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) →
        ((ProbOracleComp.runWith (dhpsiROOracle F d)
          (ys.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) c₁).bind fun s => k s.2) =
          ((ProbOracleComp.runWith (dhpsiROOracle F d)
            (ys.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
              ProbOracleComp.query ((), x))) c₂).bind fun s => k s.2) :=
      fun _ _ h =>
        RandomOracle.runWith_memoize_lookup_congr_gen _ _ (fun _ c => k c) (fun _ => hk) h
    let ν : Unit × List Bool → PMF (List Bool) := fun _ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun t => F.encode d (t • F.generator d)
    have hswap := memoize_bind_comm_lookup ν q ((), y) c _ hcongr
    change ((memoize ν q c).bind fun r => (memoize ν ((), y) r.2).bind fun r' =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (ys.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) r'.2).bind fun s => k s.2) = _
    rw [hswap]
    exact congrArg (PMF.bind (dhpsiROOracle F d ((), y) c)) (funext fun r => ih r.2)

private theorem runWith_dhpsiROOracle_queryHashes_comm (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (xs ys : List (List Bool)) (c : List ((Unit × List Bool) × List Bool))
    {γ : Type} (k : List ((Unit × List Bool) × List Bool) → PMF γ)
    (hk : ∀ c₁ c₂, (∀ x, c₁.lookup x = c₂.lookup x) → k c₁ = k c₂) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) xs) c).bind
        fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) ys) r.2).bind fun s => k s.2) =
      ((ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) ys) c).bind
        fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) xs) r.2).bind fun s => k s.2) := by
  unfold dhpsiQueryHashes
  suffices h : ∀ l₁ : List (List Bool), ∀ c,
      ((ProbOracleComp.runWith (dhpsiROOracle F d)
          (l₁.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          ((dhpsiCanonWords ys).mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) r.2).bind fun s => k s.2) =
        ((ProbOracleComp.runWith (dhpsiROOracle F d)
          ((dhpsiCanonWords ys).mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) c).bind fun r =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (l₁.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
              ProbOracleComp.query ((), x))) r.2).bind fun s => k s.2) from
    h (dhpsiCanonWords xs) c
  intro l₁
  induction l₁ with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons x l₁ ih =>
    intro c
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_apply, Prod.map, id_def, PMF.pure_bind]
    have hstep : ∀ r,
        ((ProbOracleComp.runWith (dhpsiROOracle F d)
            (l₁.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
              ProbOracleComp.query ((), x))) r).bind fun s =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            ((dhpsiCanonWords ys).mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
              ProbOracleComp.query ((), x))) s.2).bind fun t => k t.2) =
          ((ProbOracleComp.runWith (dhpsiROOracle F d)
            ((dhpsiCanonWords ys).mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
              ProbOracleComp.query ((), x))) r).bind fun s =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (l₁.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
                ProbOracleComp.query ((), x))) s.2).bind fun t => k t.2) := fun r => ih r
    simp_rw [hstep]
    exact runWith_dhpsiROOracle_queryOne_comm_list F d ((), x) (dhpsiCanonWords ys) c _
      (fun _ _ h =>
        RandomOracle.runWith_memoize_lookup_congr_gen _ _ (fun _ c => k c) (fun _ => hk) h)

private theorem runWith_dhpsiROOracle_hashList_cons_snd (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (x : List Bool) (ls : List (List Bool))
    (c : List ((Unit × List Bool) × List Bool)) :
    (ProbOracleComp.runWith (dhpsiROOracle F d)
        ((x :: ls).mapM fun z => (z, ·) <$> (List.take (dhpsiHashLen F d) <$>
          ProbOracleComp.query ((), z))) c).map Prod.snd =
      (dhpsiROOracle F d ((), x) c).bind fun r =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (ls.mapM fun z => (z, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), z))) r.2).map Prod.snd := by
  simp_rw [← PMF.bind_pure_comp]
  simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Prod.map, id_def, PMF.pure_bind]

private theorem runWith_dhpsiROOracle_queryHashes_filter (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (keep xs : List (List Bool)) (c : List ((Unit × List Bool) × List Bool))
    (hc : ∀ x ∈ keep, (c.lookup ((), x)).isSome) :
    (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords xs)) c).map Prod.snd =
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d)
          (dhpsiCanonDiff (dhpsiCanonWords xs) keep)) c).map Prod.snd := by
  unfold dhpsiQueryHashes
  have hcw : dhpsiCanonWords (dhpsiCanonDiff (dhpsiCanonWords xs) keep) =
      (dhpsiCanonWords xs).filter fun x => !decide (x ∈ keep) := by
    rw [← dhpsiCanonDiff_eq_filter]
    exact dhpsiCanonWords_idem _
  rw [dhpsiCanonWords_idem, hcw]
  suffices h : ∀ ls : List (List Bool), ∀ c, (∀ x ∈ keep, (c.lookup ((), x)).isSome) →
      (ProbOracleComp.runWith (dhpsiROOracle F d)
          (ls.mapM fun x => (x, ·) <$> (List.take (dhpsiHashLen F d) <$>
            ProbOracleComp.query ((), x))) c).map Prod.snd =
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          ((ls.filter fun x => !decide (x ∈ keep)).mapM fun x => (x, ·) <$>
            (List.take (dhpsiHashLen F d) <$> ProbOracleComp.query ((), x))) c).map Prod.snd from
    h (dhpsiCanonWords xs) c hc
  intro ls
  induction ls with
  | nil => intro c _; simp [ProbOracleComp.runWith_pure]
  | cons x ls ih =>
    intro c hc
    by_cases hx : x ∈ keep
    · rcases Option.isSome_iff_exists.mp (hc x hx) with ⟨v, hv⟩
      have hdrop : (List.filter (fun z => !decide (z ∈ keep)) (x :: ls)) =
          ls.filter fun z => !decide (z ∈ keep) := by simp [hx]
      have hpt : dhpsiROOracle F d ((), x) c = PMF.pure (v, c) := by
        simp [dhpsiROOracle, memoize, hv]
      rw [hdrop, runWith_dhpsiROOracle_hashList_cons_snd, hpt, PMF.pure_bind]
      exact ih c hc
    · have hkeep_f : (List.filter (fun z => !decide (z ∈ keep)) (x :: ls)) =
          x :: ls.filter fun z => !decide (z ∈ keep) := by simp [hx]
      rw [hkeep_f, runWith_dhpsiROOracle_hashList_cons_snd, runWith_dhpsiROOracle_hashList_cons_snd]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨w, st'⟩ hm => ?_
      refine ih st' fun z hz => ?_
      rcases hlu : c.lookup ((), x) with _ | v
      · simp only [dhpsiROOracle, memoize, hlu, Bind.bind, Pure.pure, PMF.support_bind,
          Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, rfl⟩
        by_cases hzx : ((), z) = ((), x)
        · simp [hzx, List.lookup]
        · simpa [List.lookup, beq_false_of_ne hzx] using hc z hz
      · simp only [dhpsiROOracle, memoize, hlu, Pure.pure, PMF.support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact hc z hz

private theorem pairs_eq_map_lookup_of_nodup {α : Type}
    {s : List ((Unit × List Bool) × List Bool)} (hnod : (s.map Prod.fst).Nodup)
    {pairs : List (List Bool × α)} :
    ∀ {xs : List (List Bool)}, pairs.map Prod.fst = xs →
      ∀ (get : List Bool × α → List Bool),
        (∀ p ∈ pairs, (((), p.1), get p) ∈ s) →
        pairs.map get = xs.map fun x => (s.lookup ((), x)).getD [] := by
  intro xs hfst get hget
  rw [← hfst, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < pairs.length := by simpa [← hfst] using hi
  simp only [List.getElem_map, Function.comp_apply]
  rw [(List.lookup_eq_some_iff_mem hnod).mpr (hget _ (List.getElem_mem hi')), Option.getD_some]

private theorem dhpsiBlindWord_zmod_val (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (w : List Bool) :
    dhpsiBlindWord F d ((e : ZMod (F.order d)).val) w = dhpsiBlindWord F d e w := by
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    simp [dhpsiBlindWord_encode]
  · simp [dhpsiBlindWord, h]

private theorem dhpsiBlindWords_zmod_val (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (ws : List (List Bool)) :
    dhpsiBlindWords F d ((e : ZMod (F.order d)).val) ws = dhpsiBlindWords F d e ws := by
  unfold dhpsiBlindWords
  congr 1; exact List.map_congr_left fun w _ => dhpsiBlindWord_zmod_val F d e w

private theorem dhpsiDoubleBlindWords_zmod_val (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (ws : List (List Bool)) :
    dhpsiDoubleBlindWords F d ((e : ZMod (F.order d)).val) ws =
      dhpsiDoubleBlindWords F d e ws := by
  unfold dhpsiDoubleBlindWords
  refine List.map_congr_left fun u _ => ?_
  exact DHPSIDoubleBlindedWord.ext rfl (dhpsiBlindWord_zmod_val F d e u)

private theorem dhpsiCanonInter_canon (xs ys : List (List Bool)) :
    dhpsiCanonInter (dhpsiCanonWords xs) (dhpsiCanonWords ys) = dhpsiCanonInter xs ys := by
  unfold dhpsiCanonInter
  refine dhpsiCanonWords_eq_of_toFinset_eq ?_
  ext x; simp

private theorem dhpsiPrefixComp_noCol_finalize (F : DecodablePrimeOrderGroupFamily)
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (n : ℕ) (d : F.Desc)
    {ch : DHPSIChoice} {hA hB : List (List Bool × List Bool)}
    {st₂ : List ((Unit × List Bool) × List Bool)} {α β : ℕ}
    (hmem : ((ch, hA, hB), st₂) ∈
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F choose true n d) []).support)
    (hnc : ¬ HasOutputCollision st₂)
    (hα : α ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support)
    (hβ : β ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let resp : DHPSIServerResponseWord :=
      ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (hB.map Prod.snd)⟩
    dhpsiClientFinalizeWord F d α hA resp =
        dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet) ∧
      dhpsiServerFinalizeWord F d β hB (dhpsiClientRound3Word F d α resp) msg₁ =
        dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet) := by
  simp only [dhpsiPrefixComp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ↓reduceIte, PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨⟨ch, st₀⟩, hm₀, ⟨hA', st₁⟩, hm₁, ⟨hB', st₂'⟩, hm₂, ⟨rfl, rfl, rfl⟩, rfl⟩
  have hinv₀ := (dhpsiROInv_runWith F d (choose n d) ⟨by simp, fun _ h => by cases h⟩ hm₀).1
  obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
  obtain ⟨hinv₂, hsub₂, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
  obtain ⟨hα1, hαlt⟩ := F.mem_support_sampleNonzeroExp n d hα
  obtain ⟨hβ1, hβlt⟩ := F.mem_support_sampleNonzeroExp n d hβ
  have hαcop : α.Coprime (F.order d) :=
    ((F.prime_order d).coprime_iff_not_dvd.mpr fun hdvd =>
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)).symm
  have hβcop : β.Coprime (F.order d) :=
    ((F.prime_order d).coprime_iff_not_dvd.mpr fun hdvd =>
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)).symm
  let αu := ZMod.unitOfCoprime α hαcop
  let βu := ZMod.unitOfCoprime β hβcop
  have hαeq : (αu : ZMod (F.order d)).val = α := by
    simpa [αu] using ZMod.val_natCast_of_lt hαlt
  have hβeq : (βu : ZMod (F.order d)).val = β := by
    simpa [βu] using ZMod.val_natCast_of_lt hβlt
  have hfin := @dhpsiNoCollision_finalize_inter F d ch.clientSet ch.serverSet st₂ hA hB αu βu
    hinv₂ hnc (by simpa [dhpsiCanonWords_idem] using hAfst) (fun p hp => hsub₂ _ (hAmem p hp))
    (by simpa [dhpsiCanonWords_idem] using hBfst) hBmem
  rw [hαeq, hβeq, ← dhpsiCanonInter_canon ch.clientSet ch.serverSet] at hfin
  exact hfin

private theorem dhpsiReplayDoubleBlind_keepEntries_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (e₁ e₂ : ℕ) (hPairs : List (List Bool × List Bool)) :
    let entries := hPairs.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d e₂ p.2, dhpsiBlindWord F d (e₁ * e₂) p.2)
    let peerMsg := dhpsiBlindWords F d e₁ (hPairs.map Prod.snd)
    dhpsiReplayDoubleBlind (entries.map fun e =>
        (⟨dhpsiBlindWord F d e₁ e.2.1, e.2.2.2⟩ : DHPSIDoubleBlindedWord))
        (dhpsiCanonWords peerMsg) =
      dhpsiDoubleBlindWords F d e₂ peerMsg := by
  refine dhpsiReplayDoubleBlind_eq_doubleBlind F d e₂ _ _ (fun u hu => ?_) (fun q hq => ?_)
  · simp only [dhpsiBlindWords, dhpsiCanonWords_idem, mem_dhpsiCanonWords, List.mem_map] at hu
    rcases hu with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨⟨dhpsiBlindWord F d e₁ p.2, dhpsiBlindWord F d (e₁ * e₂) p.2⟩, ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  · simp only [List.mem_map] at hq
    rcases hq with ⟨_, ⟨p, _, rfl⟩, rfl⟩
    dsimp only; rw [dhpsiBlindWord_mul, Nat.mul_comm e₂ e₁]

private theorem exists_poly_randQueries_length_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ q_c : ℕ → ℕ, PolynomiallyBounded q_c ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ choice s,
        (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
          (spec.env.choose n d) []).support →
          (spec.randQueries choice).length ≤ q_c n := by
  obtain ⟨c_d, k_d, hd_b⟩ := hdesc
  obtain ⟨c_c, k_c, hlen_c⟩ := Probability.IsOraclePPTOn.length_le spec.henv.1
  let q_c (n : ℕ) := c_c * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k_c
  refine ⟨q_c, by dsimp [q_c]; fun_prop, fun n d hd choice s hmem => ?_⟩
  have hlin : (encDHPSISetupInput F.encDesc (n, d)).length ≤ 2 * n + 2 + c_d * (n + 1) ^ k_d := by
    have := hd_b n d hd; dsimp [encDHPSISetupInput]; enc_len
  exact (spec.hrand_len choice).trans
    ((hlen_c (n, d) _ (dhpsiROOracle F d) [] s choice hmem).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlin 1) _)))

private noncomputable def dhpsiBuildInter (Desc : Type) (in' : DHPSIBuildInput Desc) :
    List (List Bool) :=
  dhpsiCanonInter (dhpsiCanonWords in'.choice.clientSet)
    (dhpsiCanonWords in'.choice.serverSet)

section

variable (F : DecodablePrimeOrderGroupFamily)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildInter :
    ComputableInPolyTime (dhpsiBuildInter F.Desc)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) := by
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  have hc := encDHPSIBuildInput_choice_polyTime F.Desc F.encDesc hp
  exact computableInPolyTime_dhpsiCanonInter
    (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_clientSet_polyTime hc))
    (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_serverSet_polyTime hc))

private noncomputable def dhpsiBuildReplayDouble (in' : DHPSIBuildInput F.Desc) :
    List DHPSIDoubleBlindedWord :=
  let msg := dhpsiBlindWords F in'.groupParameters in'.localExp
    (in'.keepEntries.map fun e => e.2.1)
  let pairs := in'.keepEntries.map fun e =>
    (⟨dhpsiBlindWord F in'.groupParameters in'.localExp e.2.1, e.2.2.2⟩ :
      DHPSIDoubleBlindedWord)
  dhpsiReplayDoubleBlind pairs (dhpsiCanonWords msg)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildReplayDouble :
    ComputableInPolyTime (dhpsiBuildReplayDouble F)
      (encDHPSIBuildInput F.Desc F.encDesc) encDHPSIDoubleBlindedWords := by
  unfold dhpsiBuildReplayDouble
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  have hd := encDHPSIBuildInput_groupParameters_polyTime F.Desc F.encDesc hp
  have hl := encDHPSIBuildInput_localExp_polyTime F.Desc F.encDesc hp
  have hk := encDHPSIBuildInput_keepEntries_polyTime F.Desc F.encDesc hp
  let encE := encProd encBits (encProd encBits (encProd encBits encBits))
  have he21 : ComputableInPolyTime (fun q => q.keepEntries.map fun e => e.2.1)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) :=
    (ComputableInPolyTime.map ((ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
      (ComputableInPolyTime.snd encBits (encProd encBits (encProd encBits encBits))))).comp hk
  have hpairs : ComputableInPolyTime (fun q => q.keepEntries.map fun e =>
      (⟨dhpsiBlindWord F q.groupParameters q.localExp e.2.1, e.2.2.2⟩ :
        DHPSIDoubleBlindedWord))
      (encDHPSIBuildInput F.Desc F.encDesc) encDHPSIDoubleBlindedWords := by
    refine ComputableInPolyTime.mapWithInput hk ?_
    have hq := ComputableInPolyTime.id'
      (encIn := encProd (encDHPSIBuildInput F.Desc F.encDesc) encE)
    have hdb := computableInPolyTime_dhpsiBlindWord F
      (encDHPSIBuildInput_groupParameters_polyTime F.Desc F.encDesc hq.fst')
      (encDHPSIBuildInput_localExp_polyTime F.Desc F.encDesc hq.fst') hq.snd'.snd'.fst'
    exact encDHPSIDoubleBlindedWord_mk_polyTime hdb hq.snd'.snd'.snd'.snd'
  exact computableInPolyTime_dhpsiReplayDoubleBlind hpairs
    (computableInPolyTime_dhpsiCanonWords (computableInPolyTime_dhpsiBlindWords F hd hl he21))

private noncomputable def dhpsiBuildMixedWords (Desc : Type) (in' : DHPSIBuildInput Desc) :
    List (List Bool) :=
  let inter := dhpsiBuildInter Desc in'
  let interBlinded :=
    (in'.keepEntries.filter fun e => decide (e.1 ∈ inter)).map fun e => e.2.2.1
  dhpsiCanonWords (interBlinded ++ in'.randWords)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildMixedWords :
    ComputableInPolyTime (dhpsiBuildMixedWords F.Desc)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) := by
  unfold dhpsiBuildMixedWords
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  have hk := encDHPSIBuildInput_keepEntries_polyTime F.Desc F.encDesc hp
  have hr := encDHPSIBuildInput_randWords_polyTime F.Desc F.encDesc hp
  have hinter := computableInPolyTime_dhpsiBuildInter F
  let encE := encProd encBits (encProd encBits (encProd encBits encBits))
  have hfilt : ComputableInPolyTime (fun q =>
      q.keepEntries.filter fun e => decide (e.1 ∈ dhpsiBuildInter F.Desc q))
      (encDHPSIBuildInput F.Desc F.encDesc) encDHPSIKeepEntries := by
    refine ComputableInPolyTime.filterWithInput hk ?_
    have hq := ComputableInPolyTime.id'
      (encIn := encProd (encDHPSIBuildInput F.Desc F.encDesc) encE)
    exact ComputableInPolyTime.decide_mem (hinter.comp hq.fst') hq.snd'.fst'
  have hinterB : ComputableInPolyTime (fun q =>
      (q.keepEntries.filter fun e =>
        decide (e.1 ∈ dhpsiBuildInter F.Desc q)).map fun e => e.2.2.1)
      (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits) :=
    (ComputableInPolyTime.map ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
        (ComputableInPolyTime.snd encBits (encProd encBits (encProd encBits encBits)))))).comp
      hfilt
  exact computableInPolyTime_dhpsiCanonWords (hinterB.listAppend' hr)

private theorem dhpsiBuildReplayDouble_eq (n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (ch : DHPSIChoice) (exp : ℕ) (hX : List (List Bool × List Bool))
    (randWords : List (List Bool)) :
    dhpsiBuildReplayDouble F ⟨n, d, ch, exp, hX.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (exp * a.val) p.2),
      randWords⟩ = dhpsiDoubleBlindWords F d a.val (dhpsiBlindWords F d exp (hX.map Prod.snd)) := by
  dsimp only [dhpsiBuildReplayDouble]
  have hks : (hX.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
      dhpsiBlindWord F d (exp * a.val) p.2)).map (fun e => e.2.1) = hX.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [hks]
  exact dhpsiReplayDoubleBlind_keepEntries_eq F d exp a.val hX

private theorem dhpsiBuildMixedWords_eq (n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (ch : DHPSIChoice) (exp : ℕ) (hX : List (List Bool × List Bool))
    (randWords : List (List Bool)) :
    dhpsiBuildMixedWords F.Desc ⟨n, d, ch, exp, hX.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (exp * a.val) p.2),
      randWords⟩ =
      dhpsiCanonWords (dhpsiBlindWords F d a.val ((hX.filter fun p =>
        decide (p.1 ∈ dhpsiCanonInter (dhpsiCanonWords ch.clientSet)
          (dhpsiCanonWords ch.serverSet))).map Prod.snd) ++ randWords) := by
  dsimp only [dhpsiBuildMixedWords, dhpsiBuildInter, dhpsiBlindWords]
  rw [List.filter_map, List.map_map, List.map_map]
  exact (dhpsiCanonWords_append_left _ randWords).symm

private theorem dhpsiRound2_prefix_comm
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (n : ℕ) (d : F.Desc)
    (cont : DHPSIChoice → ℕ → ℕ → List (List Bool × List Bool) →
      List (List Bool × List Bool) → List ((Unit × List Bool) × List Bool) → Game) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.clientSet)) p.2).bind
            fun q =>
              (ProbOracleComp.runWith (dhpsiROOracle F d)
                (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.serverSet)) q.2).bind
                fun r => cont p.1 α β q.1 r.1 r.2) =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F choose true n d) []).bind
        fun p => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            cont p.1.1 α β p.1.2.1 p.1.2.2 p.2 := by
  unfold dhpsiPrefixComp
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ↓reduceIte,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
  have h1 : ∀ α : ℕ,
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.clientSet)) st₀).bind
          fun q =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) q.2).bind
              fun r => cont ch α β q.1 r.1 r.2) =
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.clientSet)) st₀).bind
          fun q =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) q.2).bind
              fun r =>
                (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
                  cont ch α β q.1 r.1 r.2 := fun α => by
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => PMF.bind_comm _ _ _)
  simp_rw [h1]; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => PMF.bind_comm _ _ _)

private theorem dhpsiRound2Word_prefix_comm
    (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice) (n : ℕ) (d : F.Desc)
    (cont : DHPSIChoice → ℕ → ℕ → List (List Bool × List Bool) →
      DHPSIServerResponseWord → List ((Unit × List Bool) × List Bool) → Game) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.clientSet)) p.2).bind
            fun q =>
              (ProbOracleComp.runWith (dhpsiROOracle F d)
                (dhpsiServerRound2Word F (dhpsiHashLen F d) d β
                  (dhpsiBlindWords F d α (q.1.map Prod.snd)) (dhpsiCanonWords p.1.serverSet))
                q.2).bind fun r => cont p.1 α β q.1 r.1 r.2) =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F choose true n d) []).bind
        fun p => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            let msg₁ := dhpsiBlindWords F d α (p.1.2.1.map Prod.snd)
            let resp : DHPSIServerResponseWord :=
              ⟨dhpsiDoubleBlindWords F d β msg₁,
                dhpsiBlindWords F d β (p.1.2.2.map Prod.snd)⟩
            cont p.1.1 α β p.1.2.1 resp p.2 := by
  simp only [runWith_dhpsiServerRound2Word_bind]
  exact dhpsiRound2_prefix_comm F choose n d fun ch α β hA hB st₂ =>
    cont ch α β hA ⟨dhpsiDoubleBlindWords F d β (dhpsiBlindWords F d α (hA.map Prod.snd)),
      dhpsiBlindWords F d β (hB.map Prod.snd)⟩ st₂

private theorem dhpsiRound2_prefix_comm_guess {V : Type}
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc)
    (mkIn : DHPSIChoice → List (List Bool × List Bool) → List (List Bool × List Bool) →
      ℕ → ℕ → DHPSIGuessInput F.Desc V) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []).bind fun p =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.clientSet)) p.2).bind
            fun q =>
              (ProbOracleComp.runWith (dhpsiROOracle F d)
                (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.serverSet)) q.2).bind
                fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
                  (Z.guess (mkIn p.1 q.1 r.1 α β)) r.2).map Prod.fst) =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F Z.choose true n d) []).bind
        fun p => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (Z.guess (mkIn p.1.1 p.1.2.1 p.1.2.2 α β)) p.2).map Prod.fst :=
  dhpsiRound2_prefix_comm F Z.choose n d fun ch α β hA hB st₂ =>
    (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess (mkIn ch hA hB α β)) st₂).map Prod.fst

private theorem dhpsiRound2Word_prefix_comm_guess {V : Type}
    (Z : DHPSIEnvironment F.Desc V) (n : ℕ) (d : F.Desc)
    (mkIn : DHPSIChoice → List (List Bool × List Bool) → DHPSIServerResponseWord →
      ℕ → ℕ → DHPSIGuessInput F.Desc V) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []).bind fun p =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords p.1.clientSet)) p.2).bind
            fun q =>
              (ProbOracleComp.runWith (dhpsiROOracle F d)
                (dhpsiServerRound2Word F (dhpsiHashLen F d) d β
                  (dhpsiBlindWords F d α (q.1.map Prod.snd)) (dhpsiCanonWords p.1.serverSet))
                q.2).bind fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
                  (Z.guess (mkIn p.1 q.1 r.1 α β)) r.2).map Prod.fst) =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiPrefixComp F Z.choose true n d) []).bind
        fun p => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            let msg₁ := dhpsiBlindWords F d α (p.1.2.1.map Prod.snd)
            let resp : DHPSIServerResponseWord :=
              ⟨dhpsiDoubleBlindWords F d β msg₁,
                dhpsiBlindWords F d β (p.1.2.2.map Prod.snd)⟩
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (Z.guess (mkIn p.1.1 p.1.2.1 resp α β)) p.2).map Prod.fst :=
  dhpsiRound2Word_prefix_comm F Z.choose n d fun ch α β hA resp st₂ =>
    (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess (mkIn ch hA resp α β)) st₂).map Prod.fst

private theorem dhpsiPrefixComp_guess_advantage_noCol_le {V : Type}
    (Z : DHPSIEnvironment F.Desc V) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) (G₁ G₂ : Game)
    (mkIn₁ mkIn₂ : DHPSIChoice → List (List Bool × List Bool) →
      List (List Bool × List Bool) → ℕ → ℕ → DHPSIGuessInput F.Desc V)
    (hL : G₁ = (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiPrefixComp F Z.choose true n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (Z.guess (mkIn₁ p.1.1 p.1.2.1 p.1.2.2 α β)) p.2).map Prod.fst)
    (hR : G₂ = (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiPrefixComp F Z.choose true n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            (ProbOracleComp.runWith (dhpsiROOracle F d)
              (Z.guess (mkIn₂ p.1.1 p.1.2.1 p.1.2.2 α β)) p.2).map Prod.fst)
    (heq : ∀ {ch hA hB st₂ α β},
      ((ch, hA, hB), st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiPrefixComp F Z.choose true n d) []).support →
      ¬ HasOutputCollision st₂ →
      α ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support →
      β ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support →
      mkIn₁ ch hA hB α β = mkIn₂ ch hA hB α β) :
    Game.advantage G₁ G₂ ≤ (q_pre.choose 2 : ℝ≥0) / F.order d := by
  rw [hL, hR]
  refine advantage_bind_noCollision_le F d (dhpsiPrefixComp F Z.choose true n d) hq
    (fun p st₂ => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (Z.guess (mkIn₁ p.1 p.2.1 p.2.2 α β)) st₂).map Prod.fst)
    (fun p st₂ => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (Z.guess (mkIn₂ p.1 p.2.1 p.2.2 α β)) st₂).map Prod.fst)
    fun ⟨ch, hA, hB⟩ st₂ hmem hnc => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun α hα =>
    Probability.PMF.bind_congr_on_support _ _ _ fun β hβ => ?_
  rw [heq hmem hnc hα hβ]

private theorem advantage_choose_bind_unitExp_uniform_le
    (n : ℕ) (d : F.Desc) (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice)
    (g : DHPSIChoice × List ((Unit × List Bool) × List Bool) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun e => g p (e : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p => g p a) ≤
      1 / 2 ^ n + 1 / F.order d := by
  rw [PMF.bind_comm]
  exact (F.advantage_bind_sampleNonzeroExp_le n d fun a =>
    (ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p => g p a).trans_eq
    (by simp only [one_div, add_comm])

private theorem advantage_choose_bind_unitExp_uniform_le_of_eq (G₁ G₂ : Game)
    (n : ℕ) (d : F.Desc) (choose : ℕ → F.Desc → FunctionOracleComp Unit DHPSIChoice)
    (g : DHPSIChoice × List ((Unit × List Bool) × List Bool) → ZMod (F.order d) → Game)
    (hR : G₂ = do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let p ← ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []
      g p a)
    (hL : G₁ =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (choose n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun e => g p (e : ZMod (F.order d))) :
    Game.advantage G₁ G₂ ≤ 1 / 2 ^ n + 1 / F.order d := by
  rw [hL, hR]
  exact advantage_choose_bind_unitExp_uniform_le F n d choose g

private theorem negligible_dhpsi_four_step {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {V : Type} (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ)
    {GReal GIdeal : ℕ → Game} {GRealD GNoColD : ℕ → F.Desc → Game}
    (hreal : ∀ n, GReal n = (setup n).bind (GRealD n))
    {q_pre : ℕ → ℕ} (hqpre : PolynomiallyBounded q_pre)
    (hnoCol : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GRealD n d) (GNoColD n d) ≤ ((q_pre n).choose 2 : ℝ≥0) / F.order d)
    (htop : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GNoColD n d) (dhpsiHybridGame F spec (Q n) n d) ≤
        1 / 2 ^ n + 1 / F.order d)
    (hhyb : Negligible fun n => Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
      ((setup n).bind (dhpsiHybridGame F spec 0 n)))
    (hbot : Negligible fun n =>
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n)) (GIdeal n)) :
    Negligible fun n => Game.advantage (GReal n) (GIdeal n) := by
  have hinv_pre := negligible_expected_inv_order_mul F hDDH (by fun_prop :
    PolynomiallyBounded fun n => q_pre n * q_pre n)
  have hinv_one : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    simpa only [Nat.cast_one, one_mul] using
      negligible_expected_inv_order_mul F hDDH (by fun_prop : PolynomiallyBounded fun _ => 1)
  have hnoCol_bind : ∀ n, Game.advantage (GReal n) ((setup n).bind (GNoColD n)) ≤
      ((q_pre n * q_pre n : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    intro n
    rw [hreal n]
    exact F.toPrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order (setup n) _ _ _
      fun d hd => (hnoCol n d hd).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast choose_two_le_sq (q_pre n)) (by positivity))
  have htop_bind : ∀ n, Game.advantage ((setup n).bind (GNoColD n))
      ((setup n).bind (dhpsiHybridGame F spec (Q n) n)) ≤
      1 / 2 ^ n + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    intro n
    simpa only [one_mul] using
      F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n)
        (1 / 2 ^ n) 1 _ _ fun d hd => by
          simpa only [one_mul, ← div_eq_mul_inv] using htop n d hd
  have hle : ∀ n, Game.advantage (GReal n) (GIdeal n) ≤
      ((q_pre n * q_pre n : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (1 / 2 ^ n + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) +
      Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n)) (GIdeal n) := fun n =>
    (Game.advantage_triangle _ _ _).trans (add_le_add
      ((Game.advantage_triangle _ _ _).trans (add_le_add
        ((Game.advantage_triangle _ _ _).trans (add_le_add (hnoCol_bind n) (htop_bind n)))
        le_rfl)) le_rfl)
  negligible using hle

private theorem negligible_dhpsi_bot_to_ideal {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {GBotD GUniformD GIdealD : ℕ → F.Desc → Game} {GIdeal : ℕ → Game}
    (hideal : ∀ n, GIdeal n = (setup n).bind (GIdealD n))
    {q_c : ℕ → ℕ} (hqc_poly : PolynomiallyBounded q_c)
    (hbot : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GUniformD n d) (GBotD n d) ≤ (q_c n : ℝ≥0) / 2 ^ n)
    (hunif : ∀ n, ∀ d ∈ (setup n).support,
      Game.advantage (GIdealD n d) (GUniformD n d) ≤ 1 / 2 ^ n + 1 / F.order d) :
    Negligible fun n => Game.advantage ((setup n).bind (GBotD n)) (GIdeal n) := by
  have hinv_one : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    simpa only [Nat.cast_one, one_mul] using
      negligible_expected_inv_order_mul F hDDH (by fun_prop : PolynomiallyBounded fun _ => 1)
  have hqc_neg : Negligible fun n => (q_c n : ℝ≥0) / 2 ^ n := hqc_poly.negligible_div_two_pow
  have hle : ∀ n, Game.advantage ((setup n).bind (GBotD n)) (GIdeal n) ≤
      (q_c n : ℝ≥0) / 2 ^ n +
        (1 / 2 ^ n + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := fun n => by
    rw [hideal n]
    refine (Game.advantage_triangle _ ((setup n).bind (GUniformD n)) _).trans
      (add_le_add (Game.advantage_bind_le_of_support _ _ _ fun d hd => by
          rw [Game.advantage_comm]
          exact hbot n d hd) ?_)
    simpa only [one_mul] using
      F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n)
        (1 / 2 ^ n) 1 (GUniformD n) (GIdealD n) fun d hd => by
          rw [Game.advantage_comm]
          simpa only [one_mul, ← div_eq_mul_inv] using hunif n d hd
  negligible using hle

private theorem computableInPolyTime_dhpsiGuessInput_of_view {V : Type} (encV : V ↪ List Bool)
    (view : DHPSIBuildInput F.Desc → V)
    (hview : ComputableInPolyTime view (encDHPSIBuildInput F.Desc F.encDesc) encV)
    (pub : DHPSIBuildInput F.Desc → List (List Bool))
    (hpub : ComputableInPolyTime pub (encDHPSIBuildInput F.Desc F.encDesc) (encList encBits)) :
    ComputableInPolyTime (fun in' : DHPSIBuildInput F.Desc =>
      (⟨in'.secParam, in'.groupParameters, in'.choice.state, view in',
        dhpsiBuildInter F.Desc in', pub in'⟩ : DHPSIGuessInput F.Desc V))
      (encDHPSIBuildInput F.Desc F.encDesc) (encDHPSIGuessInput F.encDesc encV) := by
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  exact encDHPSIGuessInput_mk_polyTime F.encDesc encV
    (encDHPSIBuildInput_secParam_polyTime F.Desc F.encDesc hp)
    (encDHPSIBuildInput_groupParameters_polyTime F.Desc F.encDesc hp)
    (encDHPSIChoice_state_polyTime (encDHPSIBuildInput_choice_polyTime F.Desc F.encDesc hp))
    hview (computableInPolyTime_dhpsiBuildInter F) hpub

private theorem dhpsiBuildMixedWords_eq_blindWords_map_lookup (n : ℕ) (d : F.Desc)
    (a : ZMod (F.order d)) (ch : DHPSIChoice) (exp : ℕ)
    (keepSet peerSet : List (List Bool)) {hPairs : List (List Bool × List Bool)}
    {st₁ st₂ : List ((Unit × List Bool) × List Bool)}
    (hAfst : hPairs.map Prod.fst = dhpsiCanonWords keepSet)
    (hAmem : ∀ p ∈ hPairs, (((), p.1), p.2) ∈ st₁)
    (hinv₂ : dhpsiROInv F d st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂)
    (hinter : dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet) =
      dhpsiCanonInter (dhpsiCanonWords keepSet) (dhpsiCanonWords peerSet)) :
    dhpsiBuildMixedWords F.Desc ⟨n, d, ch, exp,
      hPairs.map fun p => (p.1, p.2, dhpsiBlindWord F d a.val p.2,
        dhpsiBlindWord F d (exp * a.val) p.2),
      (dhpsiCanonDiff (dhpsiCanonWords peerSet) (dhpsiCanonWords keepSet)).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])⟩ =
      dhpsiBlindWords F d a.val
        ((dhpsiCanonWords peerSet).map fun y => (st₂.lookup ((), y)).getD []) := by
  rw [dhpsiBuildMixedWords_eq F n d a ch exp hPairs _,
    dhpsiBlindWords_eq_inter_diff F d a.val (fun y => (st₂.lookup ((), y)).getD [])
      keepSet peerSet]
  dsimp only [dhpsiBlindWords]
  rw [dhpsiCanonWords_append_left, dhpsiCanonWords_append_left]
  have hfilt : ((hPairs.filter fun p => decide (p.1 ∈ dhpsiCanonInter
      (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet))).map Prod.snd).map
        (dhpsiBlindWord F d a.val) =
      (((dhpsiCanonWords keepSet).filter fun x => decide (x ∈ dhpsiCanonInter
        (dhpsiCanonWords keepSet) (dhpsiCanonWords peerSet))).map fun y =>
        (st₂.lookup ((), y)).getD []).map (dhpsiBlindWord F d a.val) := by
    have hfilt_l : ∀ l : List (List Bool), l = hPairs.map Prod.fst →
        l.filter (fun x => decide (x ∈ dhpsiCanonInter
          (dhpsiCanonWords keepSet) (dhpsiCanonWords peerSet))) =
        (hPairs.filter fun p => decide (p.1 ∈ dhpsiCanonInter
          (dhpsiCanonWords keepSet) (dhpsiCanonWords peerSet))).map Prod.fst :=
      fun l hl => by subst hl; rw [List.filter_map]; rfl
    rw [hinter]
    conv_rhs => rw [hfilt_l _ hAfst.symm, List.map_map, List.map_map]
    conv_lhs => rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    dsimp only [Function.comp_apply]
    rw [(List.lookup_eq_some_iff_mem hinv₂.1).mpr (hsub _ (hAmem p (List.mem_filter.mp hp).1)),
      Option.getD_some]
  rw [hfilt]

private theorem runWith_dhpsiROOracle_queryHashes_filter_of_pairs
    (d : F.Desc) (keep xs : List (List Bool)) {hPairs : List (List Bool × List Bool)}
    {st : List ((Unit × List Bool) × List Bool)}
    (hnod : (st.map Prod.fst).Nodup) (hfst : hPairs.map Prod.fst = keep)
    (hmem : ∀ p ∈ hPairs, (((), p.1), p.2) ∈ st) :
    (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords xs)) st).map Prod.snd =
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonDiff (dhpsiCanonWords xs) keep))
        st).map Prod.snd := by
  have h := runWith_dhpsiROOracle_queryHashes_filter F d keep xs st fun x hx => by
    rcases List.mem_map.mp (hfst ▸ hx) with ⟨p, hp, rfl⟩
    rw [(List.lookup_eq_some_iff_mem hnod).mpr (hmem p hp)]; rfl
  simpa [dhpsiCanonWords_idem] using h

private theorem dhpsiIdealUniformD_randElems_advantage_le
    (k : List (List Bool) → Game) (n : ℕ) (d : F.Desc) {m q_c : ℕ} (hm : m ≤ q_c) :
    Game.advantage ((ProbComp.eval (dhpsiSampleRandElems F n d m)).bind k)
      (((PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
          fun s => F.encode d (s • F.generator d)) m).map List.ofFn).bind k) ≤
      (q_c : ℝ≥0) / 2 ^ n := by
  rw [PMF.bind_map]
  exact (advantage_bind_dhpsiSampleRandElems_le F n d m k).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity))

private theorem dhpsiIdealUniformD_advantage_bot_le {V : Type}
    (G : Game) (spec : DHPSIHybridSpec F V) {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hG : G = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.choose n d) []).bind fun p =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun e =>
          (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries p.1)) p.2).bind fun q =>
            (ProbComp.eval (dhpsiSampleRandElems F n d
              (spec.randQueries p.1).length)).bind fun randElems =>
                PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d)
                  (spec.env.guess (spec.buildGuessInput ⟨n, d, p.1, e,
                    q.1.map fun r => (r.1, r.2, dhpsiBlindWord F d a.val r.2,
                      dhpsiBlindWord F d (e * a.val) r.2), randElems⟩)) q.2))
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (spec.env.choose n d) []).support →
      (spec.randQueries choice).length ≤ q_c) :
    Game.advantage G (dhpsiHybridGame F spec 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  rw [hG, dhpsiHybridGame_bot_eq]
  dsimp only [Bind.bind, Pure.pure]
  refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
  rw [runWith_dhpsiSpecStage1]
  refine Game.advantage_bind_le_of_support _ _ _ fun p hm₀ => ?_
  dsimp only; rw [PMF.bind_comm]
  refine Game.advantage_bind_le_nnreal _ _ _ fun q =>
    Game.advantage_bind_le_nnreal _ _ _ fun e => ?_
  exact dhpsiIdealUniformD_randElems_advantage_le F _ n d (hqc p.1 p.2 hm₀)

end

end BridgeHelpers

section Client2Security

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable def dhpsiClient2BuildGuessInput (in' : DHPSIBuildInput F.Desc) :
    DHPSIGuessInput F.Desc DHPSIClientView2 :=
  let A₀ := dhpsiCanonWords in'.choice.clientSet
  let inter := dhpsiBuildInter F.Desc in'
  let echoed := dhpsiBuildReplayDouble F in'
  let serverBlinded := dhpsiBuildMixedWords F.Desc in'
  ⟨in'.secParam, in'.groupParameters, in'.choice.state,
    ⟨A₀, in'.localExp, ⟨echoed, serverBlinded⟩⟩, inter, []⟩

@[fun_prop] private theorem computableInPolyTime_dhpsiClient2BuildGuessInput :
    ComputableInPolyTime (dhpsiClient2BuildGuessInput F)
      (encDHPSIBuildInput F.Desc F.encDesc)
      (encDHPSIGuessInput F.encDesc encDHPSIClientView2) := by
  unfold dhpsiClient2BuildGuessInput
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  refine computableInPolyTime_dhpsiGuessInput_of_view F encDHPSIClientView2 _
    (encDHPSIClientView2_mk_polyTime
      (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_clientSet_polyTime
        (encDHPSIBuildInput_choice_polyTime F.Desc F.encDesc hp)))
      (encDHPSIBuildInput_localExp_polyTime F.Desc F.encDesc hp)
      (encDHPSIServerResponseWord_mk_polyTime
        (computableInPolyTime_dhpsiBuildReplayDouble F)
        (computableInPolyTime_dhpsiBuildMixedWords F)))
    _ (ComputableInPolyTime.const [])

private noncomputable def dhpsiClient2Spec (Z : DHPSIEnvironment F.Desc DHPSIClientView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIClientView2) :
    DHPSIHybridSpec F DHPSIClientView2 where
  encV := encDHPSIClientView2
  env := Z
  henv := hZ
  keepQueries := fun c => dhpsiCanonWords c.clientSet
  hkeep_poly := computableInPolyTime_dhpsiCanonWords
    (encDHPSIChoice_clientSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice)))
  hkeep_len := fun c => (length_dhpsiCanonWords_le c.clientSet).trans
    ((Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
      (by enc_len [encDHPSIChoice_apply]))
  hkeep_canon := fun c => dhpsiCanonWords_idem c.clientSet
  randQueries := fun c => dhpsiCanonDiff (dhpsiCanonWords c.serverSet) (dhpsiCanonWords c.clientSet)
  hrand_poly := computableInPolyTime_dhpsiCanonDiff
    (computableInPolyTime_dhpsiCanonWords
      (encDHPSIChoice_serverSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice))))
    (computableInPolyTime_dhpsiCanonWords
      (encDHPSIChoice_clientSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice))))
  hrand_len := fun c => (dhpsiCanonDiff_length_le _ _).trans
    ((length_dhpsiCanonWords_le c.serverSet).trans
      ((Cslib.Encoding.length_le_length_encList encBits c.serverSet).trans
      (by enc_len [encDHPSIChoice_apply])))
  hrand_canon := fun c => dhpsiCanonWords_idem _
  hrand_nodup := fun c => nodup_dhpsiCanonDiff _ _
  hdisjoint := fun c x hx => by simp [mem_dhpsiCanonDiff, hx]
  buildGuessInput := dhpsiClient2BuildGuessInput F
  hbuild_poly := computableInPolyTime_dhpsiClient2BuildGuessInput F

private noncomputable def dhpsiClient2RealNoColD
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) : Game := do
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let α ← ProbComp.eval (F.sampleNonzeroExp n d)
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
  let (resp, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨A₀, α, resp⟩, dhpsiCanonInter A₀ B₀, []⟩) st₂).map Prod.fst

private theorem dhpsiClient2Real_advantage_noCol_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) :
    Game.advantage (dhpsiClient2RealGame F (fun _ => PMF.pure d) Z n)
      (dhpsiClient2RealNoColD F Z n d) ≤ (q_pre.choose 2 : ℝ≥0) / F.order d := by
  let mkResp := fun α β (hA hB : List (List Bool × List Bool)) =>
    (⟨dhpsiDoubleBlindWords F d β (dhpsiBlindWords F d α (hA.map Prod.snd)),
      dhpsiBlindWords F d β (hB.map Prod.snd)⟩ : DHPSIServerResponseWord)
  refine dhpsiPrefixComp_guess_advantage_noCol_le F Z n d hq _ _
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.clientSet, α, mkResp α β hA hB⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB), []⟩)
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.clientSet, α, mkResp α β hA hB⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩)
    ?_ ?_ (fun hmem hnc hα hβ => by
      rw [(dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hα hβ).1])
  · simp only [dhpsiClient2RealGame, PMF.pure_bind, Bind.bind]
    exact dhpsiRound2Word_prefix_comm_guess F Z n d fun ch hA resp α _ =>
      ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.clientSet, α, resp⟩,
        dhpsiClientFinalizeWord F d α hA resp, []⟩
  · simp only [dhpsiClient2RealNoColD, Bind.bind]
    exact dhpsiRound2Word_prefix_comm_guess F Z n d fun ch _ resp α _ =>
      ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.clientSet, α, resp⟩,
        dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩

private noncomputable def dhpsiClient2RealUniformβD
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) : Game := do
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let α ← ProbComp.eval (F.sampleNonzeroExp n d)
  let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
  let (hB, st₂) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
  let resp : DHPSIServerResponseWord :=
    ⟨dhpsiDoubleBlindWords F d β.val msg₁, dhpsiBlindWords F d β.val (hB.map Prod.snd)⟩
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨A₀, α, resp⟩, dhpsiCanonInter A₀ B₀, []⟩) st₂).map Prod.fst

private theorem dhpsiClient2RealNoCol_advantage_uniformβ_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiClient2RealNoColD F Z n d) (dhpsiClient2RealUniformβD F Z n d) ≤
      1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiClient2RealNoColD, Bind.bind]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
  dsimp only; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun β => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ =>
    congrArg (PMF.bind _) (funext fun α => ?_))
  rw [runWith_dhpsiServerRound2Word_bind]
  simp only [dhpsiDoubleBlindWords_zmod_val, dhpsiBlindWords_zmod_val]

private theorem dhpsiClient2BuildGuessInput_eq_real
    (n : ℕ) (d : F.Desc) (a : ZMod (F.order d)) (ch : DHPSIChoice) (α : ℕ)
    {hA : List (List Bool × List Bool)} {st₁ st₂ : List ((Unit × List Bool) × List Bool)}
    (hAfst : hA.map Prod.fst = dhpsiCanonWords ch.clientSet)
    (hAmem : ∀ p ∈ hA, (((), p.1), p.2) ∈ st₁)
    (hinv₂ : dhpsiROInv F d st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂) :
    let keepEntries := hA.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (α * a.val) p.2)
    let randWords := (dhpsiCanonDiff (dhpsiCanonWords ch.serverSet)
      (dhpsiCanonWords ch.clientSet)).map fun y =>
      dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])
    let A₀ := dhpsiCanonWords ch.clientSet
    let B₀ := dhpsiCanonWords ch.serverSet
    let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
    let resp : DHPSIServerResponseWord :=
      ⟨dhpsiDoubleBlindWords F d a.val msg₁,
        dhpsiBlindWords F d a.val (B₀.map fun y => (st₂.lookup ((), y)).getD [])⟩
    dhpsiClient2BuildGuessInput F ⟨n, d, ch, α, keepEntries, randWords⟩ =
      ⟨n, d, ch.state, ⟨A₀, α, resp⟩, dhpsiCanonInter A₀ B₀, []⟩ := by
  dsimp only [dhpsiClient2BuildGuessInput, dhpsiBuildInter]
  rw [dhpsiBuildReplayDouble_eq F n d a ch α hA _,
    dhpsiBuildMixedWords_eq_blindWords_map_lookup F n d a ch α ch.clientSet ch.serverSet
      hAfst hAmem hinv₂ hsub rfl]

private theorem dhpsiClient2RealUniformβD_eq_hybrid_top
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (hZ : Z.IsPPT F.encDesc encDHPSIClientView2)
    (L n : ℕ) (d : F.Desc)
    (hL : ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiSpecStage1 F (dhpsiClient2Spec F Z hZ) n d) []).support,
      ∀ ps st₂, (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d)
          ((dhpsiClient2Spec F Z hZ).randQueries res.1.1)) res.2).support →
        st₂.length ≤ L) :
    dhpsiClient2RealUniformβD F Z n d = dhpsiHybridGame F (dhpsiClient2Spec F Z hZ) L n d := by
  rw [dhpsiHybridGame_top_eq F (dhpsiClient2Spec F Z hZ) L n d hL]
  dsimp only [dhpsiClient2RealUniformβD, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [runWith_dhpsiSpecStage1]
  dsimp only [dhpsiClient2Spec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₀⟩ hm₀ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hA, st₁⟩ hm₁ => ?_
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  dsimp only
  dsimp only at hm₁
  have hinv₀ := (dhpsiROInv_runWith F d (Z.choose n d) ⟨by simp, fun _ h => by cases h⟩ hm₀).1
  obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
  rw [dhpsiCanonWords_idem] at hAfst
  have hfilt : ∀ p ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) st₁).support,
      let A₀ := dhpsiCanonWords ch.clientSet
      let B₀ := dhpsiCanonWords ch.serverSet
      let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
      let resp : DHPSIServerResponseWord :=
        ⟨dhpsiDoubleBlindWords F d a.val msg₁, dhpsiBlindWords F d a.val (p.1.map Prod.snd)⟩
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.guess ⟨n, d, ch.state, ⟨A₀, α, resp⟩, dhpsiCanonInter A₀ B₀, []⟩) p.2).map Prod.fst =
        (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state, ⟨A₀, α,
          ⟨dhpsiDoubleBlindWords F d a.val msg₁, dhpsiBlindWords F d a.val (B₀.map fun y =>
            (p.2.lookup ((), y)).getD [])⟩⟩, dhpsiCanonInter A₀ B₀, []⟩) p.2).map Prod.fst := by
    intro ⟨hB, st₂⟩ hm₂
    obtain ⟨hinv₂, -, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
    rw [dhpsiCanonWords_idem] at hBfst
    rw [pairs_eq_map_lookup_of_nodup hinv₂.1 hBfst Prod.snd hBmem]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hfilt]
  have hfilter := runWith_dhpsiROOracle_queryHashes_filter_of_pairs F d
    (dhpsiCanonWords ch.clientSet) ch.serverSet hinv₁.1 hAfst hAmem
  rw [pmf_bind_snd _ fun st₂ => PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.clientSet, α,
      ⟨dhpsiDoubleBlindWords F d a.val (dhpsiBlindWords F d α (hA.map Prod.snd)),
        dhpsiBlindWords F d a.val ((dhpsiCanonWords ch.serverSet).map fun y =>
          (st₂.lookup ((), y)).getD [])⟩⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩) st₂)]
  rw [hfilter, ← pmf_bind_snd]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ps, st₂⟩ hm₂ => ?_
  obtain ⟨hinv₂, hsub, -, -⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
  rw [dhpsiClient2BuildGuessInput_eq_real F n d a ch α hAfst hAmem hinv₂ hsub]

private noncomputable def dhpsiClient2IdealUniformβD
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) : Game := do
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let inter := dhpsiCanonInter A₀ B₀
  let α ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let randElems ← ProbComp.eval (dhpsiSampleRandElems F n d (B₀.length - inter.length))
  let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
  let echoed := dhpsiDoubleBlindWords F d β.val msg₁
  let interHashes := (hA.filter fun p => decide (p.1 ∈ inter)).map Prod.snd
  let serverBlinded := dhpsiCanonWords (dhpsiBlindWords F d β.val interHashes ++ randElems)
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨A₀, α, ⟨echoed, serverBlinded⟩⟩, inter, []⟩) st₁).map Prod.fst

private theorem dhpsiClient2Ideal_advantage_uniformβ_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiClient2IdealGame F (fun _ => PMF.pure d) (dhpsiClient2Sim F) Z n)
      (dhpsiClient2IdealUniformβD F Z n d) ≤ 1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiClient2IdealGame, dhpsiClient2Sim, dhpsiPeerSimCore, map_eq_bind_pure_comp,
    PMF.pure_bind, Bind.bind, Pure.pure, ProbOracleComp.runWith_freeMBind,
    ProbOracleComp.runWith_sample, runWith_freeMPure, PMF.bind_map, PMF.bind_bind,
    Function.comp_apply, dhpsiCanonWords_idem]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
  dsimp only; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun β => congrArg (PMF.bind _) (funext fun α => ?_))
  simp only [dhpsiCanonWords_dhpsiCanonInter, dhpsiCanonInter_dhpsiCanonInter_left,
    dhpsiDoubleBlindWords_zmod_val, dhpsiBlindWords_zmod_val]

private theorem dhpsiClient2IdealUniformβD_advantage_bot_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2) (hZ : Z.IsPPT F.encDesc encDHPSIClientView2)
    {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.choose n d) []).support →
      ((dhpsiClient2Spec F Z hZ).randQueries choice).length ≤ q_c) :
    Game.advantage (dhpsiClient2IdealUniformβD F Z n d)
      (dhpsiHybridGame F (dhpsiClient2Spec F Z hZ) 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  refine dhpsiIdealUniformD_advantage_bot_le F _ (dhpsiClient2Spec F Z hZ) n d ?_ hqc
  dsimp only [dhpsiClient2IdealUniformβD, dhpsiClient2Spec, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun p =>
    congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun q => ?_))))
  rw [length_sub_dhpsiCanonInter_eq_length_diff p.1.clientSet p.1.serverSet]
  refine congrArg (PMF.bind _) (funext fun randElems => congrArg (PMF.map Prod.fst)
    (congrArg (ProbOracleComp.runWith (dhpsiROOracle F d) · q.2) (congrArg Z.guess ?_)))
  dsimp only [dhpsiClient2BuildGuessInput, dhpsiBuildInter]
  rw [dhpsiBuildReplayDouble_eq F n d a p.1 α q.1 randElems,
    dhpsiBuildMixedWords_eq F n d a p.1 α q.1 randElems]

private theorem dhpsiClient2Real_negligible (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIClientView2) :
    Negligible fun n =>
      Game.advantage (dhpsiClient2RealGame F setup Z n)
        (dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) Z n) := by
  let spec := dhpsiClient2Spec F Z hZ
  obtain ⟨Q, -, -, hL, hhyb⟩ := negligible_advantage_dhpsiHybrid_of_DDH F setup hDDH hdesc spec
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ :=
    dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  obtain ⟨q_c, hqc_poly, hqc⟩ := exists_poly_randQueries_length_le F spec hdesc
  refine negligible_dhpsi_four_step F hDDH spec Q
    (GRealD := fun n d => dhpsiClient2RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := dhpsiClient2RealNoColD F Z)
    (fun n => by simp [dhpsiClient2RealGame]) hqpre_poly
    (fun n d hd => dhpsiClient2Real_advantage_noCol_le F Z n d (hqpre n d hd))
    (fun n d hd => by
      rw [← dhpsiClient2RealUniformβD_eq_hybrid_top F Z hZ (Q n) n d (hL n d hd)]
      simpa only [Nat.cast_one] using dhpsiClient2RealNoCol_advantage_uniformβ_le F Z n d)
    hhyb
    (negligible_dhpsi_bot_to_ideal F hDDH
      (GUniformD := dhpsiClient2IdealUniformβD F Z)
      (GIdealD := fun n d => dhpsiClient2IdealGame F (fun _ => PMF.pure d) (dhpsiClient2Sim F) Z n)
      (fun n => by simp [dhpsiClient2IdealGame]) hqc_poly
      (fun n d hd => dhpsiClient2IdealUniformβD_advantage_bot_le F Z hZ n d (hqc n d hd))
      (fun n d _ => by
        simpa only [Nat.cast_one] using dhpsiClient2Ideal_advantage_uniformβ_le F Z n d))

private theorem dhpsiClient2Secure_of_hdesc (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    DHPSIClient2Secure F setup :=
  ⟨dhpsiClient2Sim F, isOraclePPTOn_dhpsiClient2Sim F, fun Z hZ =>
    dhpsiClient2Real_negligible F setup hDDH hdesc Z hZ⟩

end Client2Security

section Client3Security

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable def dhpsiClient2To3Env (Z : DHPSIEnvironment F.Desc DHPSIClientView3) :
    DHPSIEnvironment F.Desc DHPSIClientView2 where
  choose := Z.choose
  guess := fun gIn => Z.guess ⟨gIn.secParam, gIn.groupParameters, gIn.state,
    ⟨gIn.view.clientSet, gIn.view.keyExp, gIn.view.response,
      dhpsiClientRound3Word F gIn.groupParameters gIn.view.keyExp gIn.view.response⟩,
    gIn.clientOutput, gIn.clientOutput⟩

private theorem isPPT_dhpsiClient2To3Env (Z : DHPSIEnvironment F.Desc DHPSIClientView3)
    (hZ : Z.IsPPT F.encDesc encDHPSIClientView3) :
    (dhpsiClient2To3Env F Z).IsPPT F.encDesc encDHPSIClientView2 := by
  refine ⟨hZ.1, hZ.2.preprocess ?_⟩
  have hp := ComputableInPolyTime.id'
    (encIn := encDHPSIGuessInput F.encDesc encDHPSIClientView2)
  have hn := encDHPSIGuessInput_secParam_polyTime F.encDesc encDHPSIClientView2 hp
  have hd := encDHPSIGuessInput_groupParameters_polyTime F.encDesc encDHPSIClientView2 hp
  have hs := encDHPSIGuessInput_state_polyTime F.encDesc encDHPSIClientView2 hp
  have hv := encDHPSIGuessInput_view_polyTime F.encDesc encDHPSIClientView2 hp
  have ho := encDHPSIGuessInput_clientOutput_polyTime F.encDesc encDHPSIClientView2 hp
  have hcs := encDHPSIClientView2_clientSet_polyTime hv
  have hkey := encDHPSIClientView2_keyExp_polyTime hv
  have hresp := encDHPSIClientView2_response_polyTime hv
  have hview3 := encDHPSIClientView3_mk_polyTime hcs hkey hresp
    (computableInPolyTime_dhpsiClientRound3Word F hd hkey hresp)
  exact encDHPSIGuessInput_mk_polyTime F.encDesc encDHPSIClientView3 hn hd hs hview3 ho ho

private theorem dhpsiClient3Ideal_eq_client2Ideal (setup : ℕ → PMF F.Desc)
    (Z : DHPSIEnvironment F.Desc DHPSIClientView3) (n : ℕ) :
    dhpsiClient3IdealGame F setup (dhpsiClient3Sim F) Z n =
      dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) (dhpsiClient2To3Env F Z) n := by
  simp only [dhpsiClient3IdealGame, dhpsiClient2IdealGame, dhpsiClient3Sim, dhpsiClient2To3Env,
    ProbOracleComp.runWith_freeMBind, runWith_freeMPure, Bind.bind, Pure.pure,
    PMF.bind_bind, PMF.pure_bind]

private theorem dhpsiClient3Real_advantage_client2Real_pt_le
    (Z : DHPSIEnvironment F.Desc DHPSIClientView3) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) :
    Game.advantage (dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n)
      (dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n) ≤
      ((q_pre).choose 2 : ℝ≥0) / F.order d := by
  let mkResp := fun α β (hA hB : List (List Bool × List Bool)) =>
    (⟨dhpsiDoubleBlindWords F d β (dhpsiBlindWords F d α (hA.map Prod.snd)),
      dhpsiBlindWords F d β (hB.map Prod.snd)⟩ : DHPSIServerResponseWord)
  refine dhpsiPrefixComp_guess_advantage_noCol_le F Z n d hq _ _
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.clientSet, α, mkResp α β hA hB,
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB),
      dhpsiServerFinalizeWord F d β hB (dhpsiClientRound3Word F d α (mkResp α β hA hB))
        (dhpsiBlindWords F d α (hA.map Prod.snd))⟩)
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.clientSet, α, mkResp α β hA hB,
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB),
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB)⟩)
    ?_ ?_ (fun hmem hnc hα hβ => by
      obtain ⟨h1, h2⟩ := dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hα hβ
      rw [h1, h2])
  · simp only [dhpsiClient3RealGame, PMF.pure_bind, Bind.bind]
    exact dhpsiRound2_prefix_comm_guess F Z n d fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.clientSet, α, mkResp α β hA hB,
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB),
      dhpsiServerFinalizeWord F d β hB (dhpsiClientRound3Word F d α (mkResp α β hA hB))
        (dhpsiBlindWords F d α (hA.map Prod.snd))⟩
  · simp only [dhpsiClient2RealGame, dhpsiClient2To3Env, PMF.pure_bind, Bind.bind]
    exact dhpsiRound2Word_prefix_comm_guess F (dhpsiClient2To3Env F Z) n d fun ch hA resp α _ =>
      ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.clientSet, α, resp⟩,
        dhpsiClientFinalizeWord F d α hA resp, []⟩

private theorem dhpsiClient3Real_advantage_client2Real_le
    (setup : ℕ → PMF F.Desc) (Z : DHPSIEnvironment F.Desc DHPSIClientView3)
    (hZ : Z.IsPPT F.encDesc encDHPSIClientView3)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    Negligible fun n =>
      Game.advantage (dhpsiClient3RealGame F setup Z n)
        (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n) := by
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ :=
    dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  have hle : ∀ n, Game.advantage (dhpsiClient3RealGame F setup Z n)
      (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n) ≤
      ((q_pre n * q_pre n : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    fun n => by
    rw [show dhpsiClient3RealGame F setup Z n =
        (setup n).bind fun d => dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n by
          simp [dhpsiClient3RealGame],
      show dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n =
        (setup n).bind fun d =>
          dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n by
          simp [dhpsiClient2RealGame]]
    refine F.toPrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order (setup n)
      ((q_pre n * q_pre n : ℕ) : ℝ≥0)
      (fun d => dhpsiClient3RealGame F (fun _ => PMF.pure d) Z n)
      (fun d => dhpsiClient2RealGame F (fun _ => PMF.pure d) (dhpsiClient2To3Env F Z) n)
      fun d hd => ?_
    simpa only [zero_add] using (dhpsiClient3Real_advantage_client2Real_pt_le F Z n d
      (hqpre n d hd)).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (choose_two_le_sq
      (q_pre n))) (zero_le : 0 ≤ (F.order d : ℝ≥0)))
  have hinv := negligible_expected_inv_order_mul F hDDH (by fun_prop :
    PolynomiallyBounded fun n => q_pre n * q_pre n)
  negligible using hle

private theorem dhpsiClient3Secure_of_hdesc (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    DHPSIClient3Secure F setup := by
  refine ⟨dhpsiClient3Sim F, isOraclePPTOn_dhpsiClient3Sim F, fun Z hZ => ?_⟩
  have hrel := dhpsiClient3Real_advantage_client2Real_le F setup Z hZ hDDH hdesc
  have hideal := dhpsiClient2Real_negligible F setup hDDH hdesc
    (dhpsiClient2To3Env F Z) (isPPT_dhpsiClient2To3Env F Z hZ)
  have hle : ∀ n, Game.advantage (dhpsiClient3RealGame F setup Z n)
      (dhpsiClient3IdealGame F setup (dhpsiClient3Sim F) Z n) ≤
      Game.advantage (dhpsiClient3RealGame F setup Z n)
        (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n) +
      Game.advantage (dhpsiClient2RealGame F setup (dhpsiClient2To3Env F Z) n)
        (dhpsiClient2IdealGame F setup (dhpsiClient2Sim F) (dhpsiClient2To3Env F Z) n) := by
    intro n
    rw [dhpsiClient3Ideal_eq_client2Ideal]
    exact Game.advantage_triangle _ _ _
  negligible using hle

end Client3Security

section Server2Security

variable (F : DecodablePrimeOrderGroupFamily)

private theorem runWith_dhpsiROOracle_queryHashes_nil (d : F.Desc)
    (c : List ((Unit × List Bool) × List Bool)) :
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) []) c =
      PMF.pure ([], c) := by
  simp [dhpsiQueryHashes, dhpsiCanonWords, ProbOracleComp.runWith_pure]

private noncomputable def dhpsiServer2BuildGuessInput (in' : DHPSIBuildInput F.Desc) :
    DHPSIGuessInput F.Desc DHPSIServerView2 :=
  ⟨in'.secParam, in'.groupParameters, in'.choice.state,
    ⟨dhpsiCanonWords in'.choice.serverSet, in'.localExp, dhpsiCanonWords in'.randWords⟩,
    dhpsiBuildInter F.Desc in', []⟩

@[fun_prop] private theorem computableInPolyTime_dhpsiServer2BuildGuessInput :
    ComputableInPolyTime (dhpsiServer2BuildGuessInput F)
      (encDHPSIBuildInput F.Desc F.encDesc)
      (encDHPSIGuessInput F.encDesc encDHPSIServerView2) := by
  unfold dhpsiServer2BuildGuessInput
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  refine computableInPolyTime_dhpsiGuessInput_of_view F encDHPSIServerView2 _
    (encDHPSIServerView2_mk_polyTime
      (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_serverSet_polyTime
        (encDHPSIBuildInput_choice_polyTime F.Desc F.encDesc hp)))
      (encDHPSIBuildInput_localExp_polyTime F.Desc F.encDesc hp)
      (computableInPolyTime_dhpsiCanonWords
        (encDHPSIBuildInput_randWords_polyTime F.Desc F.encDesc hp)))
    _ (ComputableInPolyTime.const [])

private noncomputable def dhpsiServer2Spec (Z : DHPSIEnvironment F.Desc DHPSIServerView2)
    (hZ : Z.IsPPT F.encDesc encDHPSIServerView2) : DHPSIHybridSpec F DHPSIServerView2 where
  encV := encDHPSIServerView2
  env := Z
  henv := hZ
  keepQueries := fun _ => []
  hkeep_poly := ComputableInPolyTime.const []
  hkeep_len := fun _ => by simp
  hkeep_canon := fun _ => rfl
  randQueries := fun c => dhpsiCanonWords c.clientSet
  hrand_poly := computableInPolyTime_dhpsiCanonWords
    (encDHPSIChoice_clientSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice)))
  hrand_len := fun c => (length_dhpsiCanonWords_le c.clientSet).trans
    ((Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
      (by enc_len [encDHPSIChoice_apply]))
  hrand_canon := fun c => dhpsiCanonWords_idem c.clientSet
  hrand_nodup := fun c => nodup_dhpsiCanonWords c.clientSet
  hdisjoint := fun _ _ hx => by cases hx
  buildGuessInput := dhpsiServer2BuildGuessInput F
  hbuild_poly := computableInPolyTime_dhpsiServer2BuildGuessInput F

private noncomputable def dhpsiServer2RealNoColD
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (n : ℕ) (d : F.Desc) : Game := do
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let α ← ProbComp.eval (F.sampleNonzeroExp n d)
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
  let (_, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
    (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁⟩, dhpsiCanonInter A₀ B₀, []⟩) st₂).map Prod.fst

private theorem dhpsiServer2Real_advantage_noCol_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) :
    Game.advantage (dhpsiServer2RealGame F (fun _ => PMF.pure d) Z n)
      (dhpsiServer2RealNoColD F Z n d) ≤ (q_pre.choose 2 : ℝ≥0) / F.order d := by
  let mkResp := fun α β (hA hB : List (List Bool × List Bool)) =>
    (⟨dhpsiDoubleBlindWords F d β (dhpsiBlindWords F d α (hA.map Prod.snd)),
      dhpsiBlindWords F d β (hB.map Prod.snd)⟩ : DHPSIServerResponseWord)
  refine dhpsiPrefixComp_guess_advantage_noCol_le F Z n d hq _ _
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB), []⟩)
    (fun ch hA _ α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd)⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩)
    ?_ ?_ (fun hmem hnc hα hβ => by
      rw [(dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hα hβ).1])
  · simp only [dhpsiServer2RealGame, PMF.pure_bind, Bind.bind]
    exact dhpsiRound2Word_prefix_comm_guess F Z n d fun ch hA resp α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd)⟩,
      dhpsiClientFinalizeWord F d α hA resp, []⟩
  · simp only [dhpsiServer2RealNoColD, Bind.bind]
    exact dhpsiRound2Word_prefix_comm_guess F Z n d fun ch hA _ α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd)⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩

private noncomputable def dhpsiServer2RealUniformαD
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let msg₁ := dhpsiBlindWords F d α.val (hA.map Prod.snd)
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁⟩, dhpsiCanonInter A₀ B₀, []⟩) st₁).map Prod.fst

private theorem dhpsiServer2RealNoCol_advantage_uniformα_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiServer2RealNoColD F Z n d) (dhpsiServer2RealUniformαD F Z n d) ≤
      1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiServer2RealNoColD, Bind.bind]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => congrArg (PMF.bind _) (funext fun α =>
    ?_))
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => ?_)
  dsimp only; simp only [dhpsiBlindWords_zmod_val]
  exact congrArg (PMF.bind _) (funext fun β =>
    (runWith_dhpsiServerRound2Word_bind F (dhpsiHashLen F d) d β _ _ _ st₁ _).trans
      (RandomOracle.runWith_memoize_discard_prog _
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) _ st₁))

private theorem dhpsiServer2RealUniformαD_eq_hybrid_top
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (hZ : Z.IsPPT F.encDesc encDHPSIServerView2)
    (L n : ℕ) (d : F.Desc)
    (hL : ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiSpecStage1 F (dhpsiServer2Spec F Z hZ) n d) []).support,
      ∀ ps st₂, (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d)
          ((dhpsiServer2Spec F Z hZ).randQueries res.1.1)) res.2).support →
        st₂.length ≤ L) :
    dhpsiServer2RealUniformαD F Z n d = dhpsiHybridGame F (dhpsiServer2Spec F Z hZ) L n d := by
  rw [dhpsiHybridGame_top_eq F (dhpsiServer2Spec F Z hZ) L n d hL]
  dsimp only [dhpsiServer2RealUniformαD, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [runWith_dhpsiSpecStage1]
  dsimp only [dhpsiServer2Spec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₀⟩ hm₀ => ?_
  dsimp only
  rw [runWith_dhpsiROOracle_queryHashes_nil, PMF.pure_bind, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun β => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hA, st₁⟩ hm₁ => ?_
  dsimp only at hm₁ ⊢
  have hinv₀ := (dhpsiROInv_runWith F d (Z.choose n d) ⟨by simp, fun _ h => by cases h⟩ hm₀).1
  obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
  rw [dhpsiCanonWords_idem] at hAfst
  dsimp only [dhpsiServer2BuildGuessInput, dhpsiBuildInter]
  rw [pairs_eq_map_lookup_of_nodup hinv₁.1 hAfst Prod.snd hAmem, dhpsiBlindWords, List.map_map]
  rfl

private theorem dhpsiServer2Ideal_advantage_bot_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView2) (hZ : Z.IsPPT F.encDesc encDHPSIServerView2)
    {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.choose n d) []).support →
      ((dhpsiServer2Spec F Z hZ).randQueries choice).length ≤ q_c) :
    Game.advantage (dhpsiServer2IdealGame F (fun _ => PMF.pure d) (dhpsiServer2Sim F) Z n)
      (dhpsiHybridGame F (dhpsiServer2Spec F Z hZ) 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  rw [dhpsiHybridGame_bot_eq]
  have hL : dhpsiServer2IdealGame F (fun _ => PMF.pure d) (dhpsiServer2Sim F) Z n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ =>
        (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []).bind fun (ch, st₀) =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            (ProbComp.eval (dhpsiSampleRandElems F n d (dhpsiCanonWords ch.clientSet).length)).bind
              fun randWords =>
                let A₀ := dhpsiCanonWords ch.clientSet
                let B₀ := dhpsiCanonWords ch.serverSet
                (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
                  ⟨B₀, β, dhpsiCanonWords randWords⟩, dhpsiCanonInter A₀ B₀, []⟩) st₀).map
                  Prod.fst := by
    rw [PMF.bind_const]
    simp only [dhpsiServer2IdealGame, dhpsiServer2Sim, PMF.pure_bind, Bind.bind, Pure.pure,
      ProbOracleComp.runWith_freeMBind, ProbOracleComp.runWith_sample, runWith_freeMPure,
      PMF.bind_map, PMF.bind_bind, Function.comp_apply, dhpsiCanonWords_idem]
  rw [hL]
  refine Game.advantage_bind_le_nnreal _ _ _ fun _ => ?_
  dsimp only [Bind.bind, Pure.pure]
  rw [runWith_dhpsiSpecStage1]
  dsimp only [dhpsiServer2Spec]
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨ch, st₀⟩ hm₀ => ?_
  dsimp only
  rw [runWith_dhpsiROOracle_queryHashes_nil, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun β => ?_
  dsimp only [dhpsiServer2BuildGuessInput, dhpsiBuildInter]
  rw [PMF.bind_map]
  exact (advantage_bind_dhpsiSampleRandElems_le F n d (dhpsiCanonWords ch.clientSet).length
    fun randWords => PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d)
      (Z.guess ⟨n, d, ch.state, ⟨dhpsiCanonWords ch.serverSet, β, dhpsiCanonWords randWords⟩,
        dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet), []⟩)
      st₀)).trans (div_le_div_of_nonneg_right (by exact_mod_cast hqc ch st₀ hm₀) (by positivity))

private theorem dhpsiServer2Secure_of_hdesc (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    DHPSIServer2Secure F setup := by
  refine ⟨dhpsiServer2Sim F, isOraclePPTOn_dhpsiServer2Sim F, fun Z hZ => ?_⟩
  let spec := dhpsiServer2Spec F Z hZ
  obtain ⟨Q, -, -, hL, hhyb⟩ := negligible_advantage_dhpsiHybrid_of_DDH F setup hDDH hdesc spec
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ := dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  obtain ⟨q_c, hqc_poly, hqc⟩ := exists_poly_randQueries_length_le F spec hdesc
  refine negligible_dhpsi_four_step F hDDH spec Q
    (GRealD := fun n d => dhpsiServer2RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := dhpsiServer2RealNoColD F Z)
    (fun n => by simp [dhpsiServer2RealGame]) hqpre_poly
    (fun n d hd => dhpsiServer2Real_advantage_noCol_le F Z n d (hqpre n d hd))
    (fun n d hd => by
      rw [← dhpsiServer2RealUniformαD_eq_hybrid_top F Z hZ (Q n) n d (hL n d hd)]
      simpa only [Nat.cast_one] using dhpsiServer2RealNoCol_advantage_uniformα_le F Z n d)
    hhyb
    ?_
  have hle : ∀ n, Game.advantage ((setup n).bind (dhpsiHybridGame F spec 0 n))
      (dhpsiServer2IdealGame F setup (dhpsiServer2Sim F) Z n) ≤
      (q_c n : ℝ≥0) / 2 ^ n := fun n => by
    rw [show dhpsiServer2IdealGame F setup (dhpsiServer2Sim F) Z n = (setup n).bind fun d =>
        dhpsiServer2IdealGame F (fun _ => PMF.pure d) (dhpsiServer2Sim F) Z n by
      simp [dhpsiServer2IdealGame]]
    exact Game.advantage_bind_le_of_support _ _ _ fun d hd => by
      rw [Game.advantage_comm]
      exact dhpsiServer2Ideal_advantage_bot_le F Z hZ n d (hqc n d hd)
  negligible using hle

end Server2Security

section Server3Security

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable def dhpsiServer3BuildGuessInput (in' : DHPSIBuildInput F.Desc) :
    DHPSIGuessInput F.Desc DHPSIServerView3 :=
  let B₀ := dhpsiCanonWords in'.choice.serverSet
  let inter := dhpsiBuildInter F.Desc in'
  let echoed₂ := dhpsiBuildReplayDouble F in'
  let msg₁ := dhpsiBuildMixedWords F.Desc in'
  ⟨in'.secParam, in'.groupParameters, in'.choice.state,
    ⟨B₀, in'.localExp, msg₁, echoed₂⟩, inter, inter⟩

@[fun_prop] private theorem computableInPolyTime_dhpsiServer3BuildGuessInput :
    ComputableInPolyTime (dhpsiServer3BuildGuessInput F)
      (encDHPSIBuildInput F.Desc F.encDesc)
      (encDHPSIGuessInput F.encDesc encDHPSIServerView3) := by
  unfold dhpsiServer3BuildGuessInput
  have hp := ComputableInPolyTime.id' (encIn := encDHPSIBuildInput F.Desc F.encDesc)
  refine computableInPolyTime_dhpsiGuessInput_of_view F encDHPSIServerView3 _
    (encDHPSIServerView3_mk_polyTime
      (computableInPolyTime_dhpsiCanonWords (encDHPSIChoice_serverSet_polyTime
        (encDHPSIBuildInput_choice_polyTime F.Desc F.encDesc hp)))
      (encDHPSIBuildInput_localExp_polyTime F.Desc F.encDesc hp)
      (computableInPolyTime_dhpsiBuildMixedWords F)
      (computableInPolyTime_dhpsiBuildReplayDouble F))
    _ (computableInPolyTime_dhpsiBuildInter F)

private noncomputable def dhpsiServer3Spec (Z : DHPSIEnvironment F.Desc DHPSIServerView3)
    (hZ : Z.IsPPT F.encDesc encDHPSIServerView3) : DHPSIHybridSpec F DHPSIServerView3 where
  encV := encDHPSIServerView3
  env := Z
  henv := hZ
  keepQueries := fun c => dhpsiCanonWords c.serverSet
  hkeep_poly := computableInPolyTime_dhpsiCanonWords
    (encDHPSIChoice_serverSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice)))
  hkeep_len := fun c => (length_dhpsiCanonWords_le c.serverSet).trans
    ((Cslib.Encoding.length_le_length_encList encBits c.serverSet).trans
      (by enc_len [encDHPSIChoice_apply]))
  hkeep_canon := fun c => dhpsiCanonWords_idem c.serverSet
  randQueries := fun c => dhpsiCanonDiff (dhpsiCanonWords c.clientSet) (dhpsiCanonWords c.serverSet)
  hrand_poly := computableInPolyTime_dhpsiCanonDiff
    (computableInPolyTime_dhpsiCanonWords
      (encDHPSIChoice_clientSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice))))
    (computableInPolyTime_dhpsiCanonWords
      (encDHPSIChoice_serverSet_polyTime (ComputableInPolyTime.id' (encIn := encDHPSIChoice))))
  hrand_len := fun c => (dhpsiCanonDiff_length_le _ _).trans
    ((length_dhpsiCanonWords_le c.clientSet).trans
      ((Cslib.Encoding.length_le_length_encList encBits c.clientSet).trans
      (by enc_len [encDHPSIChoice_apply])))
  hrand_canon := fun _ => dhpsiCanonWords_idem _
  hrand_nodup := fun _ => nodup_dhpsiCanonDiff _ _
  hdisjoint := fun _ _ hx => by simp [mem_dhpsiCanonDiff, hx]
  buildGuessInput := dhpsiServer3BuildGuessInput F
  hbuild_poly := computableInPolyTime_dhpsiServer3BuildGuessInput F

private noncomputable def dhpsiServer3RealNoColD
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) : Game := do
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let α ← ProbComp.eval (F.sampleNonzeroExp n d)
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let msg₁ := dhpsiBlindWords F d α (hA.map Prod.snd)
  let (hB, st₂) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
  let resp : DHPSIServerResponseWord :=
    ⟨dhpsiDoubleBlindWords F d β msg₁, dhpsiBlindWords F d β (hB.map Prod.snd)⟩
  let echoed₂ := dhpsiClientRound3Word F d α resp
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁, echoed₂⟩,
      dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩) st₂).map Prod.fst

private theorem dhpsiServer3Real_advantage_noCol_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) {q_pre : ℕ} (n : ℕ) (d : F.Desc)
    (hq : (dhpsiPrefixComp F Z.choose true n d).IsQueryBounded q_pre) :
    Game.advantage (dhpsiServer3RealGame F (fun _ => PMF.pure d) Z n)
      (dhpsiServer3RealNoColD F Z n d) ≤ (q_pre.choose 2 : ℝ≥0) / F.order d := by
  let mkResp := fun α β (hA hB : List (List Bool × List Bool)) =>
    (⟨dhpsiDoubleBlindWords F d β (dhpsiBlindWords F d α (hA.map Prod.snd)),
      dhpsiBlindWords F d β (hB.map Prod.snd)⟩ : DHPSIServerResponseWord)
  refine dhpsiPrefixComp_guess_advantage_noCol_le F Z n d hq _ _
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd),
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB),
      dhpsiServerFinalizeWord F d β hB (dhpsiClientRound3Word F d α (mkResp α β hA hB))
        (dhpsiBlindWords F d α (hA.map Prod.snd))⟩)
    (fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd),
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet),
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet)⟩)
    ?_ ?_ (fun hmem hnc hα hβ => by
      obtain ⟨h1, h2⟩ := dhpsiPrefixComp_noCol_finalize F Z.choose n d hmem hnc hα hβ
      rw [h1, h2])
  · simp only [dhpsiServer3RealGame, PMF.pure_bind, Bind.bind]
    exact dhpsiRound2_prefix_comm_guess F Z n d fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd),
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiClientFinalizeWord F d α hA (mkResp α β hA hB),
      dhpsiServerFinalizeWord F d β hB (dhpsiClientRound3Word F d α (mkResp α β hA hB))
        (dhpsiBlindWords F d α (hA.map Prod.snd))⟩
  · simp only [dhpsiServer3RealNoColD, Bind.bind]
    exact dhpsiRound2_prefix_comm_guess F Z n d fun ch hA hB α β => ⟨n, d, ch.state,
      ⟨dhpsiCanonWords ch.serverSet, β, dhpsiBlindWords F d α (hA.map Prod.snd),
        dhpsiClientRound3Word F d α (mkResp α β hA hB)⟩,
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet),
      dhpsiCanonInter (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet)⟩

private noncomputable def dhpsiServer3RealUniformαD
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let (hA, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) A₀) st₀
  let (hB, st₂) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let msg₁ := dhpsiBlindWords F d α.val (hA.map Prod.snd)
  let echoed₂ := dhpsiDoubleBlindWords F d α.val (dhpsiBlindWords F d β (hB.map Prod.snd))
  (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, choice.state,
    ⟨B₀, β, msg₁, echoed₂⟩, dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩) st₂).map Prod.fst

private theorem dhpsiServer3RealNoCol_advantage_uniformα_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiServer3RealNoColD F Z n d) (dhpsiServer3RealUniformαD F Z n d) ≤
      1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiServer3RealNoColD, Bind.bind]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => congrArg (PMF.bind _) (funext fun α =>
    ?_))
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hA, st₁⟩ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨hB, st₂⟩ =>
    congrArg (PMF.bind _) (funext fun β => ?_))
  dsimp only
  simp only [dhpsiClientRound3Word, dhpsiDoubleBlindWords_zmod_val, dhpsiBlindWords_zmod_val]

private theorem dhpsiServer3BuildGuessInput_eq_real
    (n : ℕ) (d : F.Desc) (a : ZMod (F.order d)) (ch : DHPSIChoice) (β : ℕ)
    {hB : List (List Bool × List Bool)} {st₁ st₂ : List ((Unit × List Bool) × List Bool)}
    (hBfst : hB.map Prod.fst = dhpsiCanonWords ch.serverSet)
    (hBmem : ∀ p ∈ hB, (((), p.1), p.2) ∈ st₁)
    (hinv₂ : dhpsiROInv F d st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂) :
    let keepEntries := hB.map fun p =>
      (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (β * a.val) p.2)
    let randWords := (dhpsiCanonDiff (dhpsiCanonWords ch.clientSet)
      (dhpsiCanonWords ch.serverSet)).map fun x =>
      dhpsiBlindWord F d a.val ((st₂.lookup ((), x)).getD [])
    let A₀ := dhpsiCanonWords ch.clientSet
    let B₀ := dhpsiCanonWords ch.serverSet
    let msg₁ := dhpsiBlindWords F d a.val (A₀.map fun x => (st₂.lookup ((), x)).getD [])
    let echoed₂ := dhpsiDoubleBlindWords F d a.val
      (dhpsiBlindWords F d β (B₀.map fun y => (st₂.lookup ((), y)).getD []))
    dhpsiServer3BuildGuessInput F ⟨n, d, ch, β, keepEntries, randWords⟩ =
      ⟨n, d, ch.state, ⟨B₀, β, msg₁, echoed₂⟩, dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩ := by
  dsimp only [dhpsiServer3BuildGuessInput, dhpsiBuildInter]
  rw [dhpsiBuildReplayDouble_eq F n d a ch β hB _,
    pairs_eq_map_lookup_of_nodup hinv₂.1 hBfst Prod.snd (fun p hp => hsub _ (hBmem p hp)),
    dhpsiBuildMixedWords_eq_blindWords_map_lookup F n d a ch β ch.serverSet ch.clientSet
      hBfst hBmem hinv₂ hsub (dhpsiCanonInter_comm _ _)]

private theorem dhpsiServer3RealUniformαD_swap
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    {ch : DHPSIChoice} {st₀ : List ((Unit × List Bool) × List Bool)} (hinv₀ : dhpsiROInv F d st₀) :
    ((ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.clientSet)) st₀).bind
      fun (hA, st₁) => (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) st₁).bind
        fun (hB, st₂) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
          let A₀ := dhpsiCanonWords ch.clientSet; let B₀ := dhpsiCanonWords ch.serverSet
          let msg₁ := dhpsiBlindWords F d a.val (hA.map Prod.snd)
          let echoed₂ := dhpsiDoubleBlindWords F d a.val (dhpsiBlindWords F d β (hB.map Prod.snd))
          (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
            ⟨B₀, β, msg₁, echoed₂⟩, dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩) st₂).map
            Prod.fst) =
      (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) st₀).bind
        fun (hB, st₁) => (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen
          F d) (dhpsiCanonDiff (dhpsiCanonWords ch.clientSet) (dhpsiCanonWords ch.serverSet)))
          st₁).bind fun (_, st₂) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess
              (dhpsiServer3BuildGuessInput F ⟨n, d, ch, β, hB.map (fun p => (p.1, p.2,
                dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (β * a.val) p.2)),
                (dhpsiCanonDiff (dhpsiCanonWords ch.clientSet)
                  (dhpsiCanonWords ch.serverSet)).map fun x =>
                  dhpsiBlindWord F d a.val ((st₂.lookup ((), x)).getD [])⟩)) st₂).map
              Prod.fst := by
  let k : List ((Unit × List Bool) × List Bool) → Game := fun st₂ =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
      let A₀ := dhpsiCanonWords ch.clientSet; let B₀ := dhpsiCanonWords ch.serverSet
      let msg₁ := dhpsiBlindWords F d a.val (A₀.map fun x => (st₂.lookup ((), x)).getD [])
      let echoed₂ := dhpsiDoubleBlindWords F d a.val
        (dhpsiBlindWords F d β (B₀.map fun y => (st₂.lookup ((), y)).getD []))
      (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
        ⟨B₀, β, msg₁, echoed₂⟩, dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩) st₂).map Prod.fst
  have hk_congr : ∀ c₁ c₂, (∀ q, c₁.lookup q = c₂.lookup q) → k c₁ = k c₂ := fun c₁ c₂ hl => by
    refine congrArg (PMF.bind _) (funext fun β => ?_)
    have hA_lu : (dhpsiCanonWords ch.clientSet).map (fun x => (c₁.lookup ((), x)).getD []) =
        (dhpsiCanonWords ch.clientSet).map (fun x => (c₂.lookup ((), x)).getD []) :=
      List.map_congr_left fun x _ => by rw [hl ((), x)]
    have hB_lu : (dhpsiCanonWords ch.serverSet).map (fun y => (c₁.lookup ((), y)).getD []) =
        (dhpsiCanonWords ch.serverSet).map (fun y => (c₂.lookup ((), y)).getD []) :=
      List.map_congr_left fun y _ => by rw [hl ((), y)]
    dsimp only [k]; rw [hA_lu, hB_lu]; exact RandomOracle.runWith_memoize_lookup_congr _ _ hl
  have hL_lu :
      ((ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.clientSet)) st₀).bind
        fun (hA, st₁) => (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) st₁).bind
          fun (hB, st₂) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun β =>
            let A₀ := dhpsiCanonWords ch.clientSet; let B₀ := dhpsiCanonWords ch.serverSet
            let msg₁ := dhpsiBlindWords F d a.val (hA.map Prod.snd)
            let echoed₂ := dhpsiDoubleBlindWords F d a.val (dhpsiBlindWords F d β (hB.map Prod.snd))
            (ProbOracleComp.runWith (dhpsiROOracle F d) (Z.guess ⟨n, d, ch.state,
              ⟨B₀, β, msg₁, echoed₂⟩, dhpsiCanonInter A₀ B₀, dhpsiCanonInter A₀ B₀⟩) st₂).map
              Prod.fst) =
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.clientSet)) st₀).bind
          fun r => (ProbOracleComp.runWith (dhpsiROOracle F d)
            (dhpsiQueryHashes (dhpsiHashLen F d) (dhpsiCanonWords ch.serverSet)) r.2).bind
            fun s => k s.2 := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hA, st₁⟩ hm₁ => ?_
    obtain ⟨hinv₁, -, hAfst, hAmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
    rw [dhpsiCanonWords_idem] at hAfst
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hB, st₂⟩ hm₂ => ?_
    obtain ⟨hinv₂, hsub, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
    rw [dhpsiCanonWords_idem] at hBfst; dsimp only [k]
    rw [pairs_eq_map_lookup_of_nodup hinv₂.1 hAfst Prod.snd (fun p hp => hsub _ (hAmem p hp)),
      pairs_eq_map_lookup_of_nodup hinv₂.1 hBfst Prod.snd hBmem]
  rw [hL_lu, runWith_dhpsiROOracle_queryHashes_comm F d _ _ st₀ k hk_congr]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hB, st₁⟩ hm₁ => ?_
  obtain ⟨hinv₁, -, hBfst, hBmem⟩ := dhpsiQueryHashes_support_spec F d _ hinv₀ hm₁
  rw [dhpsiCanonWords_idem] at hBfst
  have hfilter := runWith_dhpsiROOracle_queryHashes_filter_of_pairs F d
    (dhpsiCanonWords ch.serverSet) ch.clientSet hinv₁.1 hBfst hBmem
  rw [pmf_bind_snd _ k, hfilter, ← pmf_bind_snd]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ps, st₂⟩ hm₂ => ?_
  obtain ⟨hinv₂, hsub, -, -⟩ := dhpsiQueryHashes_support_spec F d _ hinv₁ hm₂
  refine congrArg (PMF.bind _) (funext fun β => ?_)
  dsimp only [k]
  rw [dhpsiServer3BuildGuessInput_eq_real F n d a ch β hBfst hBmem hinv₂ hsub]

private theorem dhpsiServer3RealUniformαD_eq_hybrid_top
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (hZ : Z.IsPPT F.encDesc encDHPSIServerView3)
    (L n : ℕ) (d : F.Desc)
    (hL : ∀ res ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiSpecStage1 F (dhpsiServer3Spec F Z hZ) n d) []).support,
      ∀ ps st₂, (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d)
          ((dhpsiServer3Spec F Z hZ).randQueries res.1.1)) res.2).support →
        st₂.length ≤ L) :
    dhpsiServer3RealUniformαD F Z n d = dhpsiHybridGame F (dhpsiServer3Spec F Z hZ) L n d := by
  rw [dhpsiHybridGame_top_eq F (dhpsiServer3Spec F Z hZ) L n d hL]
  dsimp only [dhpsiServer3RealUniformαD, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [runWith_dhpsiSpecStage1]
  dsimp only [dhpsiServer3Spec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₀⟩ hm₀ => ?_
  dsimp only
  have hinv₀ := (dhpsiROInv_runWith F d (Z.choose n d) ⟨by simp, fun _ h => by cases h⟩ hm₀).1
  rw [dhpsiServer3RealUniformαD_swap F Z n d a hinv₀]
  refine congrArg (PMF.bind _) (funext fun ⟨hB, st₁⟩ => ?_)
  exact PMF.bind_comm _ _ _

private noncomputable def dhpsiServer3IdealUniformαD
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let (choice, st₀) ← ProbOracleComp.runWith (dhpsiROOracle F d) (Z.choose n d) []
  let A₀ := dhpsiCanonWords choice.clientSet
  let B₀ := dhpsiCanonWords choice.serverSet
  let inter := dhpsiCanonInter A₀ B₀
  let β ← ProbComp.eval (F.sampleNonzeroExp n d)
  let (hB, st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₀
  let randElems ← ProbComp.eval (dhpsiSampleRandElems F n d (A₀.length - inter.length))
  let serverBlinded := dhpsiBlindWords F d β (hB.map Prod.snd)
  let echoed₂ := dhpsiDoubleBlindWords F d α.val serverBlinded
  let interHashes := (hB.filter fun p => decide (p.1 ∈ inter)).map Prod.snd
  let msg₁ := dhpsiCanonWords (dhpsiBlindWords F d α.val interHashes ++ randElems)
  (ProbOracleComp.runWith (dhpsiROOracle F d)
    (Z.guess ⟨n, d, choice.state, ⟨B₀, β, msg₁, echoed₂⟩, inter, inter⟩) st₁).map Prod.fst

private theorem dhpsiServer3Ideal_advantage_uniformα_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (n : ℕ) (d : F.Desc) :
    Game.advantage (dhpsiServer3IdealGame F (fun _ => PMF.pure d) (dhpsiServer3Sim F) Z n)
      (dhpsiServer3IdealUniformαD F Z n d) ≤ 1 / 2 ^ n + 1 / F.order d := by
  refine advantage_choose_bind_unitExp_uniform_le_of_eq F _ _ n d Z.choose _ rfl ?_
  simp only [dhpsiServer3IdealGame, dhpsiServer3Sim, dhpsiPeerSimCore, map_eq_bind_pure_comp,
    PMF.pure_bind, Bind.bind, Pure.pure, ProbOracleComp.runWith_freeMBind,
    ProbOracleComp.runWith_sample, runWith_freeMPure, PMF.bind_map, PMF.bind_bind,
    Function.comp_apply, dhpsiCanonWords_idem]
  refine congrArg (PMF.bind _) (funext fun ⟨ch, st₀⟩ => ?_)
  dsimp only; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β => ?_))
  simp only [dhpsiCanonWords_dhpsiCanonInter, dhpsiCanonInter_dhpsiCanonInter_right,
    dhpsiDoubleBlindWords_zmod_val, dhpsiBlindWords_zmod_val]

private theorem dhpsiServer3IdealUniformαD_advantage_bot_le
    (Z : DHPSIEnvironment F.Desc DHPSIServerView3) (hZ : Z.IsPPT F.encDesc encDHPSIServerView3)
    {q_c : ℕ} (n : ℕ) (d : F.Desc)
    (hqc : ∀ choice s, (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
        (Z.choose n d) []).support →
      ((dhpsiServer3Spec F Z hZ).randQueries choice).length ≤ q_c) :
    Game.advantage (dhpsiServer3IdealUniformαD F Z n d)
      (dhpsiHybridGame F (dhpsiServer3Spec F Z hZ) 0 n d) ≤ (q_c : ℝ≥0) / 2 ^ n := by
  refine dhpsiIdealUniformD_advantage_bot_le F _ (dhpsiServer3Spec F Z hZ) n d ?_ hqc
  dsimp only [dhpsiServer3IdealUniformαD, dhpsiServer3Spec, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun p =>
    congrArg (PMF.bind _) (funext fun β => congrArg (PMF.bind _) (funext fun q => ?_))))
  rw [show (dhpsiCanonWords p.1.clientSet).length - (dhpsiCanonInter (dhpsiCanonWords p.1.clientSet)
      (dhpsiCanonWords p.1.serverSet)).length = (dhpsiCanonDiff (dhpsiCanonWords p.1.clientSet)
      (dhpsiCanonWords p.1.serverSet)).length from by
    rw [dhpsiCanonInter_comm (dhpsiCanonWords p.1.clientSet)]
    exact length_sub_dhpsiCanonInter_eq_length_diff p.1.serverSet p.1.clientSet]
  refine congrArg (PMF.bind _) (funext fun randElems => congrArg (PMF.map Prod.fst)
    (congrArg (ProbOracleComp.runWith (dhpsiROOracle F d) · q.2) (congrArg Z.guess ?_)))
  dsimp only [dhpsiServer3BuildGuessInput, dhpsiBuildInter]
  rw [dhpsiBuildReplayDouble_eq F n d a p.1 β q.1 randElems,
    dhpsiBuildMixedWords_eq F n d a p.1 β q.1 randElems]

private theorem dhpsiServer3Secure_of_hdesc (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    DHPSIServer3Secure F setup := by
  refine ⟨dhpsiServer3Sim F, isOraclePPTOn_dhpsiServer3Sim F, fun Z hZ => ?_⟩
  let spec := dhpsiServer3Spec F Z hZ
  obtain ⟨Q, -, -, hL, hhyb⟩ := negligible_advantage_dhpsiHybrid_of_DDH F setup hDDH hdesc spec
  obtain ⟨q_pre, hqpre_poly, hqpre⟩ := dhpsiPrefixComp_isQueryBounded F Z.choose hZ.1 true hdesc
  obtain ⟨q_c, hqc_poly, hqc⟩ := exists_poly_randQueries_length_le F spec hdesc
  refine negligible_dhpsi_four_step F hDDH spec Q
    (GRealD := fun n d => dhpsiServer3RealGame F (fun _ => PMF.pure d) Z n)
    (GNoColD := dhpsiServer3RealNoColD F Z)
    (fun n => by simp [dhpsiServer3RealGame]) hqpre_poly
    (fun n d hd => dhpsiServer3Real_advantage_noCol_le F Z n d (hqpre n d hd))
    (fun n d hd => by
      rw [← dhpsiServer3RealUniformαD_eq_hybrid_top F Z hZ (Q n) n d (hL n d hd)]
      simpa only [Nat.cast_one] using dhpsiServer3RealNoCol_advantage_uniformα_le F Z n d)
    hhyb
    (negligible_dhpsi_bot_to_ideal F hDDH
      (GUniformD := dhpsiServer3IdealUniformαD F Z)
      (GIdealD := fun n d => dhpsiServer3IdealGame F (fun _ => PMF.pure d) (dhpsiServer3Sim F) Z n)
      (fun n => by simp [dhpsiServer3IdealGame]) hqc_poly
      (fun n d hd => dhpsiServer3IdealUniformαD_advantage_bot_le F Z hZ n d (hqc n d hd))
      (fun n d _ => by
        simpa only [Nat.cast_one] using dhpsiServer3Ideal_advantage_uniformα_le F Z n d))

end Server3Security

end HybridCore

end Cslib.Crypto.Protocols.DHPSI

namespace Cslib.Crypto.PrimeOrderGroupFamily.DDH

open Cslib.Crypto.Protocols.DHPSI

/-- Under `DDH` with polynomially bounded sampled group descriptions, 2-message word-level
`DH-PSI` achieves adaptive ROM semi-honest client security. -/
theorem dhpsiClient2Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIClient2Secure F setup :=
  dhpsiClient2Secure_of_hdesc F setup hDDH hdesc

/-- Under `DDH` with polynomially bounded sampled group descriptions, 3-message word-level
`DH-PSI` achieves adaptive ROM semi-honest client security. -/
theorem dhpsiClient3Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIClient3Secure F setup :=
  dhpsiClient3Secure_of_hdesc F setup hDDH hdesc

/-- Under `DDH` with polynomially bounded sampled group descriptions, 2-message word-level
`DH-PSI` achieves adaptive ROM semi-honest server security. -/
theorem dhpsiServer2Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIServer2Secure F setup :=
  dhpsiServer2Secure_of_hdesc F setup hDDH hdesc

/-- Under `DDH` with polynomially bounded sampled group descriptions, 3-message word-level
`DH-PSI` achieves adaptive ROM semi-honest server security. -/
theorem dhpsiServer3Secure {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    DHPSIServer3Secure F setup :=
  dhpsiServer3Secure_of_hdesc F setup hDDH hdesc

end Cslib.Crypto.PrimeOrderGroupFamily.DDH
