/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Tactic.PolyTime

/-!
# Adaptive random-oracle security definitions for word-level Diffie–Hellman PSI

Defines the adaptive random-oracle environment, party views, simulator inputs, group-valued random
oracle `dhpsiROOracle`, real and ideal games, and semi-honest security predicates for 2-message and
3-message word-level Diffie–Hellman Private Set Intersection (`DH-PSI`, classically attributed to
Meadows (1986) and Huberman–Franklin–Hogg (1999), primary papers not consulted at source), together
with the core `simp` normalization layer for canonical word lists and blinding
operations.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.DHPSIChoice`, `Cslib.Crypto.Protocols.DHPSI.DHPSIGuessInput`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIEnvironment`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIEnvironment.IsPPT`: adaptive ROM environment and view/input
  records.
* `Cslib.Crypto.Protocols.DHPSI.DHPSIClientView2`, `Cslib.Crypto.Protocols.DHPSI.DHPSIServerView2`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIClientView3`, `Cslib.Crypto.Protocols.DHPSI.DHPSIServerView3`:
  corrupted-party views in 2-message and 3-message `DH-PSI`.
* `Cslib.Crypto.Protocols.DHPSI.DHPSIClientSimInput`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServerSimInput2`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServerSimInput3`: simulator leakage records.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiHashLen`, `Cslib.Crypto.Protocols.DHPSI.dhpsiROOracle`:
  group-encoding length bound and lazy group-valued random oracle.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiClient2RealGame`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClient2IdealGame`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIClient2Secure`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClient3RealGame`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiClient3IdealGame`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIClient3Secure`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServer2RealGame`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServer2IdealGame`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServer2Secure`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServer3RealGame`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiServer3IdealGame`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIServer3Secure`: real/ideal games and semi-honest security
  predicates.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.length_encode_le_dhpsiHashLen`,
  `Cslib.Crypto.Protocols.DHPSI.length_dhpsiBlindWord_le`,
  `Cslib.Crypto.Protocols.DHPSI.computableInPolyTime_dhpsiHashLen`: length bounds and
  polynomial-time computability for group encodings and blinded words.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_append_left`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter_canon_left`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter_canon_right`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonWords_dhpsiCanonInter`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter_inter_left`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter_inter_right`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonInter_comm`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonDiff_length_le`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiCanonDiff_eq_filter`,
  `Cslib.Crypto.Protocols.DHPSI.length_sub_dhpsiCanonInter_eq_length_diff`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWord_mul`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWord_mod`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiBlindWords_mod`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiDoubleBlindWords_mod`: canonical set and blinding
  normalization layer.

## References

Unregistered formalization; Meadows (1986) and Huberman–Franklin–Hogg (1999) were not consulted at
source.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Turing.MultiTapeTM OracleComp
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

/-- Every blinded word produced by `dhpsiBlindWord` (or `F.encode d 0` on fallback) has bit-length
at most `dhpsiHashLen F d`. -/
theorem length_dhpsiBlindWord_le (d : F.Desc) (e : ℕ) (w : List Bool) :
    ((dhpsiBlindWord F d e w).getD (F.encode d 0)).length ≤ dhpsiHashLen F d := by
  unfold dhpsiBlindWord dhpsiIsValidElemWord
  by_cases h : F.isElem (d, w) && (w != F.encode d 0) && (F.smul (d, e, w) != F.encode d 0)
  · simp only [h, ↓reduceIte, Option.getD_some]
    simp only [Bool.and_eq_true] at h
    rcases (F.isElem_eq_true_iff d w).mp h.1.1 with ⟨x, rfl⟩
    simpa [F.smul_encode] using length_encode_le_dhpsiHashLen F d _
  · simpa [h] using length_encode_le_dhpsiHashLen F d 0

/-- `dhpsiHashLen F` is computable in polynomial time in unary from a group description. -/
@[fun_prop] theorem computableInPolyTime_dhpsiHashLen {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} (hd : ComputableInPolyTime d encIn F.encDesc) :
    ComputableInPolyTime (fun c => dhpsiHashLen F (d c)) encIn encUnary := by
  polytime [dhpsiHashLen]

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
    let msg₁ := (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []
    let (respOpt, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
    let resp := respOpt.getD ⟨[], []⟩
    let clientOut := (dhpsiClientFinalizeWord F d α hA resp).getD []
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
    let msg₁ := (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []
    let (hB, st₂) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
    let resp : DHPSIServerResponseWord :=
      ((dhpsiDoubleBlindWords F d β msg₁).bind fun echoed =>
        (dhpsiBlindWords F d β (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)).getD
        ⟨[], []⟩
    let clientOut := (dhpsiClientFinalizeWord F d α hA resp).getD []
    let echoed₂ := (dhpsiClientRound3Word F d α resp).getD []
    let serverOut := (dhpsiServerFinalizeWord F d β hB echoed₂ msg₁).getD []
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
    let msg₁ := (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []
    let (respOpt, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiServerRound2Word F (dhpsiHashLen F d) d β msg₁ B₀) st₁
    let resp := respOpt.getD ⟨[], []⟩
    let clientOut := (dhpsiClientFinalizeWord F d α hA resp).getD []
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
    let msg₁ := (dhpsiBlindWords F d α (hA.map Prod.snd)).getD []
    let (hB, st₂) ←
      ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiQueryHashes (dhpsiHashLen F d) B₀) st₁
    let resp : DHPSIServerResponseWord :=
      ((dhpsiDoubleBlindWords F d β msg₁).bind fun echoed =>
        (dhpsiBlindWords F d β (hB.map Prod.snd)).map (DHPSIServerResponseWord.mk echoed)).getD
        ⟨[], []⟩
    let clientOut := (dhpsiClientFinalizeWord F d α hA resp).getD []
    let echoed₂ := (dhpsiClientRound3Word F d α resp).getD []
    let serverOut := (dhpsiServerFinalizeWord F d β hB echoed₂ msg₁).getD []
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

/-! ### Canonical word-set and blinding normalization layer -/

/-- Canonicalizing a list before appending is absorbed by the outer `dhpsiCanonWords`. -/
@[simp]
theorem dhpsiCanonWords_append_left (xs ys : List (List Bool)) :
    dhpsiCanonWords (dhpsiCanonWords xs ++ ys) = dhpsiCanonWords (xs ++ ys) :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by simp)

/-- Canonical intersection absorbs canonicalization of its left argument. -/
@[simp]
theorem dhpsiCanonInter_canon_left (xs ys : List (List Bool)) :
    dhpsiCanonInter (dhpsiCanonWords xs) ys = dhpsiCanonInter xs ys :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by simp)

/-- Canonical intersection absorbs canonicalization of its right argument. -/
@[simp]
theorem dhpsiCanonInter_canon_right (xs ys : List (List Bool)) :
    dhpsiCanonInter xs (dhpsiCanonWords ys) = dhpsiCanonInter xs ys :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by simp)

/-- Canonical intersection is already canonical under `dhpsiCanonWords`. -/
@[simp]
theorem dhpsiCanonWords_dhpsiCanonInter (xs ys : List (List Bool)) :
    dhpsiCanonWords (dhpsiCanonInter xs ys) = dhpsiCanonInter xs ys :=
  dhpsiCanonWords_idem _

/-- Intersecting `xs` with `dhpsiCanonInter xs ys` recovers `dhpsiCanonInter xs ys`. -/
@[simp]
theorem dhpsiCanonInter_inter_left (xs ys : List (List Bool)) :
    dhpsiCanonInter xs (dhpsiCanonInter xs ys) = dhpsiCanonInter xs ys :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by
    simp only [dhpsiCanonInter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      mem_dhpsiCanonWords]
    tauto)

/-- Intersecting `ys` with `dhpsiCanonInter xs ys` recovers `dhpsiCanonInter xs ys`. -/
@[simp]
theorem dhpsiCanonInter_inter_right (xs ys : List (List Bool)) :
    dhpsiCanonInter ys (dhpsiCanonInter xs ys) = dhpsiCanonInter xs ys :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by
    simp only [dhpsiCanonInter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      mem_dhpsiCanonWords]
    tauto)

/-- Canonical intersection is symmetric. -/
theorem dhpsiCanonInter_comm (xs ys : List (List Bool)) :
    dhpsiCanonInter xs ys = dhpsiCanonInter ys xs :=
  dhpsiCanonWords_eq_of_toFinset_eq (Finset.ext fun _ => by
    simp
    tauto)

/-- Canonical set difference never exceeds the length of its left argument. -/
theorem dhpsiCanonDiff_length_le (xs ys : List (List Bool)) :
    (dhpsiCanonDiff xs ys).length ≤ xs.length :=
  (length_dhpsiCanonWords_le _).trans (List.length_filter_le _ _)

/-- Canonical set difference from a canonicalized list coincides with filtering out `keep`. -/
theorem dhpsiCanonDiff_eq_filter (keep xs : List (List Bool)) :
    dhpsiCanonDiff (dhpsiCanonWords xs) keep =
      (dhpsiCanonWords xs).filter fun x => !decide (x ∈ keep) := by
  have hp₁ := pairwise_dhpsiCanonDiff (dhpsiCanonWords xs) keep
  have hp₂ := (pairwise_dhpsiCanonWords xs).filter fun x => !decide (x ∈ keep)
  exact (List.perm_of_nodup_nodup_toFinset_eq (hp₁.imp fun h => h.ne) (hp₂.imp fun h => h.ne)
    (Finset.ext fun _ => by simp [mem_dhpsiCanonDiff])).eq_of_pairwise'
    (hp₁.imp fun h => h.le) (hp₂.imp fun h => h.le)

/-- Removing the intersection cardinality from `|B₀|` gives the canonical set-difference length
`|B₀ \ A₀|`. -/
theorem length_sub_dhpsiCanonInter_eq_length_diff (A B : List (List Bool)) :
    (dhpsiCanonWords B).length - (dhpsiCanonInter A B).length =
      (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).length := by
  let sA := (dhpsiCanonWords A).toFinset
  let sB := (dhpsiCanonWords B).toFinset
  have hB : (dhpsiCanonWords B).length = sB.card :=
    (List.toFinset_card_of_nodup (nodup_dhpsiCanonWords B)).symm
  have hI : (dhpsiCanonInter A B).length = (sB ∩ sA).card := by
    rw [← List.toFinset_card_of_nodup (nodup_dhpsiCanonInter _ _)]
    congr 1
    ext x
    simp [sA, sB]
    tauto
  have hD : (dhpsiCanonDiff (dhpsiCanonWords B) (dhpsiCanonWords A)).length = (sB \ sA).card := by
    rw [← List.toFinset_card_of_nodup (nodup_dhpsiCanonDiff _ _)]
    congr 1
    ext x
    simp [sA, sB]
  rw [hB, hI, hD]
  have hpart := Finset.card_inter_add_card_sdiff sB sA
  omega

/-- Repeated word blinding multiplies exponents. -/
@[simp]
theorem dhpsiBlindWord_mul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e₁ e₂ : ℕ) (w : List Bool) :
    (dhpsiBlindWord F d e₂ w).bind (dhpsiBlindWord F d e₁) =
      dhpsiBlindWord F d (e₁ * e₂) w := by
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    rw [dhpsiBlindWord_encode, dhpsiBlindWord_encode]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases he2 : (e₂ : ZMod (F.order d)) = 0
      · simp [hx, he2]
      · simp only [hx, he2, or_self, ↓reduceIte, Option.bind_some, dhpsiBlindWord_encode,
          smul_ne_zero he2 hx, false_or, Nat.cast_mul, mul_eq_zero, or_false, smul_smul]
  · simp [dhpsiBlindWord, dhpsiIsValidElemWord, h]

/-- Word blinding depends on the exponent only modulo `F.order d`. -/
@[simp]
theorem dhpsiBlindWord_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (w : List Bool) :
    dhpsiBlindWord F d (e % F.order d) w = dhpsiBlindWord F d e w := by
  by_cases h : F.isElem (d, w)
  · rcases (F.isElem_eq_true_iff d w).mp h with ⟨x, rfl⟩
    simp [dhpsiBlindWord_encode]
  · simp [dhpsiBlindWord, dhpsiIsValidElemWord, h]

private theorem blindCond_mod_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (w : List Bool) :
    (dhpsiIsValidElemWord F d w && (F.smul (d, e % F.order d, w) != F.encode d 0)) =
      (dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0)) := by
  have hite (c : Bool) (x : List Bool) : (if c then some x else none).isSome = c := by
    cases c <;> rfl
  simpa only [dhpsiBlindWord, hite] using congrArg Option.isSome (dhpsiBlindWord_mod F d e w)

private theorem smul_mod_of_blindCond (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {e : ℕ} {w : List Bool}
    (hc : (dhpsiIsValidElemWord F d w && (F.smul (d, e, w) != F.encode d 0)) = true) :
    F.smul (d, e % F.order d, w) = F.smul (d, e, w) := by
  have h := dhpsiBlindWord_mod F d e w
  rw [dhpsiBlindWord, dhpsiBlindWord, blindCond_mod_eq] at h
  simpa only [hc, ↓reduceIte, Option.some.injEq] using h

/-- Canonicalized list blinding depends on the exponent only modulo `F.order d`. -/
@[simp]
theorem dhpsiBlindWords_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (ws : List (List Bool)) :
    dhpsiBlindWords F d (e % F.order d) ws = dhpsiBlindWords F d e ws := by
  simp only [dhpsiBlindWords, blindCond_mod_eq]
  split_ifs with h
  · exact congrArg (some ∘ dhpsiCanonWords) (List.map_congr_left fun w hw =>
      smul_mod_of_blindCond F (List.all_eq_true.mp h w hw))
  · rfl

/-- Double-blinding pairs depends on the exponent only modulo `F.order d`. -/
@[simp]
theorem dhpsiDoubleBlindWords_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (e : ℕ) (ws : List (List Bool)) :
    dhpsiDoubleBlindWords F d (e % F.order d) ws =
      dhpsiDoubleBlindWords F d e ws := by
  simp only [dhpsiDoubleBlindWords, blindCond_mod_eq]
  split_ifs with h
  · exact congrArg some (List.map_congr_left fun u hu => DHPSIDoubleBlindedWord.ext rfl
      (smul_mod_of_blindCond F (List.all_eq_true.mp h u (mem_dhpsiCanonWords.mp hu))))
  · rfl

end Cslib.Crypto.Protocols.DHPSI
