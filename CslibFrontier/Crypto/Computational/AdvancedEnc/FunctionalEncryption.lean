/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.Functional
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Functional Encryption: Adaptive/Selective IND-CPA and SIM → IND-CPA

Extends `Cslib.Crypto.FE` (`CslibFrontier/Crypto/Computational/Encryption/Functional.lean`) with
uniform strict-oracle-PPT adaptive and selective IND-CPA games, single-message selective
simulation-based security (`FESelectiveSimSecure`, unbounded simulator), the concrete and
asymptotic `SIM → IND-CPA` reduction, and checked negative attack, boundary, and non-vacuity
witnesses.

For the concrete DDH-based Inner-Product Functional Encryption (`IPFE`) construction and DDH
reduction built on these games, see `CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE`.

## Main definitions & results

* `WordFE`, `WordFunctionality`, `loggingWordOracle`, `FEAdversaryOf`, `feAdaptiveExperiment`,
  `FEAdaptiveINDCPA` ([BonehShoup2023], §15.7, Attack Game 15.9 & Definition 15.14, pp. 660–661).
* `SelectiveFEAdversaryOf`, `feSelectiveKeyOracle`, `feSelectiveExperiment`, `FESelectiveINDCPA`.
* `SelectiveFESimAdversaryOf`, `FESimulator`, `feSimRealExperiment`, `feSimIdealExperiment`,
  `FESelectiveSimSecure`, `SelectiveFEAdversaryOf.toSimAdversary`,
  `advantage_feSelectiveExperiment_le_sim`, `isPPT_selectiveToSimAdversary`,
  `FESelectiveSimSecure.feSelectiveINDCPA` (`SIM → IND-CPA`).
* Negative attacks, boundary checks, and non-vacuity witnesses:
  `cleartext_feAdaptive_advantage_eq_one`, `not_feAdaptiveINDCPA_cleartext`,
  `eval_feAdaptiveExperiment_inadmissibleQuery_eq_pure_false`, `constFE_adaptive_advantage_eq_zero`,
  `feAdaptiveINDCPA_constWordFE`, `not_feSelectiveSimSecure_cleartext`,
  `feSelectiveSimSecure_constWordFE`, `constFE_selective_advantage_eq_zero`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.7 (Definitions 15.13–15.15, Attack Game 15.9, pp. 658–661).
-/

public section

namespace Cslib.Crypto.AdvancedEnc

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared word-level logging oracle and FE families -/

/-- A security-parameter-indexed family of functional encryption schemes (`Cslib.Crypto.FE`) whose
master public keys, master secret keys, function identifiers, function secret keys, and ciphertexts
are bit words and whose messages and outputs have types `Msg` and `Out`. -/
abbrev WordFE (Msg Out : Type) : Type :=
  ℕ → FE (List Bool) (List Bool) (List Bool) (List Bool) Msg (List Bool) Out

/-- A security-parameter-indexed family of functionalities (`Cslib.Crypto.FE.Functionality`) over
word-encoded function identifiers. -/
abbrev WordFunctionality (Msg Out : Type) : Type :=
  ℕ → FE.Functionality (List Bool) Msg Out

/-- Shared logging oracle wrapper for word-level key-generation / user-corruption games: answers
query `req.2` with `answer req.2` and prepends `req.2` to the query log. -/
@[expose] def loggingWordOracle (answer : List Bool → ProbComp (List Bool))
    (req : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) := fun log => do
  let reply ← answer req.2
  return (reply, req.2 :: log)

/-- Input to the first stage of an adaptive FE adversary: unary security parameter, master public
key word, and null function key word. -/
structure FEChooseInput where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Master public key word. -/
  mpk : List Bool
  /-- Public key for the null function identifier `ε`. -/
  skNull : List Bool

/-- Bit-string encoding of `FEChooseInput`: unary `secParam`, framed `mpk`, and `skNull`. -/
enc_structure encFEChooseInput : FEChooseInput where
  secParam : encUnary,
  mpk : encBits,
  skNull : encBits

/-- Input to the guessing stage of a word-level encryption adversary: unary security parameter,
saved state, and challenge ciphertext word (shared across FE, ABE, and Broadcast Encryption). -/
structure FEGuessInput (State : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Adversary state carried across stages. -/
  state : State
  /-- Challenge ciphertext word. -/
  ct : List Bool

/-- Bit-string encoding of `FEGuessInput State` given `encState : State ↪ List Bool`. -/
enc_structure encFEGuessInput (State : Type) (encState : State ↪ List Bool) :
    FEGuessInput State where
  secParam : encUnary,
  state : encState,
  ct : encBits

/-- Input to the pre-challenge key-query stage of a selective FE adversary: unary security
parameter, commitment state, master public key word, and null function key word. -/
structure FESelectivePreInput (State₀ : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- State saved by the commitment stage. -/
  state₀ : State₀
  /-- Master public key word. -/
  mpk : List Bool
  /-- Public key for the null function identifier `ε`. -/
  skNull : List Bool

/-- Bit-string encoding of `FESelectivePreInput State₀`. -/
enc_structure encFESelectivePreInput (State₀ : Type) (encState₀ : State₀ ↪ List Bool) :
    FESelectivePreInput State₀ where
  secParam : encUnary,
  state₀ : encState₀,
  mpk : encBits,
  skNull : encBits

/-! ### Adaptive and selective IND-CPA games for Functional Encryption -/

/-- An adaptive single-challenge functional encryption adversary ([BonehShoup2023], Section 15.7,
Attack Game 15.9, pp. 660–661) carrying a typed saved state with an injective word encoding. Both
stages query the word-level key-generation oracle on channel `Unit`. -/
structure FEAdversaryOf (Msg : Type) where
  /-- Saved state type passed from `choose` to `guess`. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, mpk, skNull)`, query the key-generation oracle and output a challenge
  message pair together with saved state. -/
  choose : ℕ → List Bool → List Bool → FunctionOracleComp Unit (MessagePair Msg × State)
  /-- Stage 2: given `(n, state, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility of an adaptive FE adversary. -/
structure FEAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : FEAdversaryOf Msg) : Prop where
  /-- Stage 1 is uniform strict oracle PPT on `(n, mpk, skNull)`. -/
  choose : IsOraclePPTOn (Operation := Unit) encFEChooseInput
    (encProd (encMessagePair encMsg) A.encState)
    (fun x => A.choose x.secParam x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State A.encState) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Experiment `bit` of adaptive FE semantic security ([BonehShoup2023], Section 15.7, Attack
Game 15.9, pp. 660–661) for a word-level scheme family `E`, functionality family `F`, and
challenge-admissibility predicate `valid`. -/
@[expose] noncomputable def feAdaptiveExperiment {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (E : WordFE Msg Out)
    (F : WordFunctionality Msg Out) (A : FEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Experiment := do
  let (mpk, msk) ← (E n).setup
  let skNull ← (E n).keyGen msk (F n).null
  let ((pair, state), log₁) ←
    ((A.choose n mpk skNull).runState (loggingWordOracle ((E n).keyGen msk))).run []
  if valid n mpk pair.msg₀ pair.msg₁ then
    let ct ← (E n).encrypt mpk (pair.select bit)
    let (guess, log₂) ←
      ((A.guess n state ct).runState (loggingWordOracle ((E n).keyGen msk))).run log₁
    return guess && (F n).admissible log₂ pair
  else
    return false

/-- Asymptotic adaptive semantic security for functional encryption ([BonehShoup2023], Section 15.7,
Attack Game 15.9 and Definition 15.14, pp. 660–661): every uniform strict oracle-PPT adaptive
adversary has negligible distinguishing advantage between experiments `false` and `true` of
`feAdaptiveExperiment`. -/
@[expose] def FEAdaptiveINDCPA {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (feAdaptiveExperiment valid E F A false n))
    (fun A n => ProbComp.eval (feAdaptiveExperiment valid E F A true n))
    (FEAdversaryOf.IsPPT encMsg)

/-- A selective single-challenge FE adversary: before seeing `mpk`, it commits to a challenge
message pair `(msg₀, msg₁)` and saved state `State₀`; it then queries the key-generation oracle
both before and after receiving the challenge ciphertext. -/
structure SelectiveFEAdversaryOf (Msg : Type) where
  /-- State saved from the commitment stage to pre-challenge queries. -/
  State₀ : Type
  /-- Injective bit-string encoding of `State₀`. -/
  encState₀ : State₀ ↪ List Bool
  /-- State saved from pre-challenge queries to the guessing stage. -/
  State₁ : Type
  /-- Injective bit-string encoding of `State₁`. -/
  encState₁ : State₁ ↪ List Bool
  /-- Stage 0: commit to the challenge pair and initial state from `1ⁿ` alone. -/
  commit : ℕ → ProbComp (MessagePair Msg × State₀)
  /-- Stage 1: given `(n, st₀, mpk, skNull)`, query the key-generation oracle and output `st₁`. -/
  preQuery : ℕ → State₀ → List Bool → List Bool → FunctionOracleComp Unit State₁
  /-- Stage 2: given `(n, st₁, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State₁ → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict (oracle) PPT admissibility of a selective FE adversary. -/
structure SelectiveFEAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : SelectiveFEAdversaryOf Msg) : Prop where
  /-- Stage 0 is uniform strict PPT on `1ⁿ`. -/
  commit : IsPPTOn encUnary (encProd (encMessagePair encMsg) A.encState₀) A.commit
  /-- Stage 1 is uniform strict oracle PPT on `(n, st₀, mpk, skNull)`. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encFESelectivePreInput A.State₀ A.encState₀) A.encState₁
    (fun x => A.preQuery x.secParam x.state₀ x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, st₁, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State₁ A.encState₁) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Guarded key-generation oracle for selective FE security: answers query `fWord` with
`(E n).keyGen msk fWord` when `(F n).eval fWord pair.msg₀ = (F n).eval fWord pair.msg₁`, and
refuses inadmissible queries with `[]`. -/
@[expose] def feSelectiveKeyOracle {Msg Out : Type} [DecidableEq Out]
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (n : ℕ)
    (msk : List Bool) (pair : MessagePair Msg) (req : Unit × List Bool) :
    ProbComp (List Bool) :=
  if decide ((F n).eval req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁) then
    (E n).keyGen msk req.2
  else
    pure []

/-- Experiment `bit` of selective FE IND-CPA security with guarded key-generation oracle. -/
@[expose] noncomputable def feSelectiveExperiment {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (E : WordFE Msg Out)
    (F : WordFunctionality Msg Out) (A : SelectiveFEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Experiment := do
  let (pair, st₀) ← A.commit n
  let (mpk, msk) ← (E n).setup
  if valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁) then
    let skNull ← (E n).keyGen msk (F n).null
    let oracle := feSelectiveKeyOracle E F n msk pair
    let st₁ ← (A.preQuery n st₀ mpk skNull).run oracle
    let ct ← (E n).encrypt mpk (pair.select bit)
    (A.guess n st₁ ct).run oracle
  else
    return false

/-- Asymptotic selective IND-CPA security (`s-IND-CPA`) for a word-level functional encryption
scheme family `E` and functionality family `F`. -/
@[expose] def FESelectiveINDCPA {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (feSelectiveExperiment valid E F A false n))
    (fun A n => ProbComp.eval (feSelectiveExperiment valid E F A true n))
    (SelectiveFEAdversaryOf.IsPPT encMsg)

/-! ### Simulation-based FE security and `SIM → IND-CPA` -/

/-- A single-message selective simulation adversary for functional encryption: commits to one
message `msg` and state `st₀` before setup, then runs pre- and post-challenge key-oracle stages
returning a Boolean distinguishing guess. -/
structure SelectiveFESimAdversaryOf (Msg : Type) where
  /-- State saved from message commitment to pre-challenge queries. -/
  State₀ : Type
  /-- Injective bit-string encoding of `State₀`. -/
  encState₀ : State₀ ↪ List Bool
  /-- State saved from pre-challenge queries to the guessing stage. -/
  State₁ : Type
  /-- Injective bit-string encoding of `State₁`. -/
  encState₁ : State₁ ↪ List Bool
  /-- Stage 0: commit to a single challenge message and initial state. -/
  commit : ℕ → ProbComp (Msg × State₀)
  /-- Stage 1: given `(n, st₀, mpk, skNull)`, query the key-generation oracle and output `st₁`. -/
  preQuery : ℕ → State₀ → List Bool → List Bool → FunctionOracleComp Unit State₁
  /-- Stage 2: given `(n, st₁, ct)`, query the key-generation oracle and output a guess bit. -/
  guess : ℕ → State₁ → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict (oracle) PPT admissibility of a single-message selective FE simulation
adversary. -/
structure SelectiveFESimAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (B : SelectiveFESimAdversaryOf Msg) : Prop where
  /-- Stage 0 is uniform strict PPT on `1ⁿ`. -/
  commit : IsPPTOn encUnary (encProd encMsg B.encState₀) B.commit
  /-- Stage 1 is uniform strict oracle PPT on `(n, st₀, mpk, skNull)`. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encFESelectivePreInput B.State₀ B.encState₀) B.encState₁
    (fun x => B.preQuery x.secParam x.state₀ x.mpk x.skNull)
  /-- Stage 2 is uniform strict oracle PPT on `(n, st₁, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput B.State₁ B.encState₁) encBool
    (fun x => B.guess x.secParam x.state x.ct)

/-- A stateful (computationally unbounded) simulator for single-message selective functional
encryption: it generates `(mpk, skNull)`, simulates key queries given only `(fWord, F.eval fWord
m)`, and simulates the challenge ciphertext given only `F.eval F.null m`, without seeing `m`. -/
structure FESimulator (Out : Type) where
  /-- Internal simulator state maintained across setup, key queries, and challenge simulation. -/
  SimState : Type
  /-- Simulated setup outputting `(mpk, skNull, simState)`. -/
  simSetup : ℕ → ProbComp (List Bool × List Bool × SimState)
  /-- Simulated key-generation handler receiving `(n, fWord, F.eval fWord m, simState)`. -/
  simKey : ℕ → List Bool → Option Out → SimState → ProbComp (List Bool × SimState)
  /-- Simulated challenge encryption receiving `(n, simState, F.eval F.null m)`. -/
  simEncrypt : ℕ → SimState → Option Out → ProbComp (List Bool × SimState)

/-- Real-world experiment for single-message selective FE simulation security. -/
@[expose] noncomputable def feSimRealExperiment {Msg Out : Type}
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out)
    (B : SelectiveFESimAdversaryOf Msg) (n : ℕ) : Experiment := do
  let (msg, st₀) ← B.commit n
  let (mpk, msk) ← (E n).setup
  let skNull ← (E n).keyGen msk (F n).null
  let oracle : Unit × List Bool → ProbComp (List Bool) := fun req => (E n).keyGen msk req.2
  let st₁ ← (B.preQuery n st₀ mpk skNull).run oracle
  let ct ← (E n).encrypt mpk msg
  (B.guess n st₁ ct).run oracle

/-- Ideal-world experiment for single-message selective FE simulation security: the simulator `Sim`
receives only `F.eval F.null msg` and `F.eval fWord msg` on queried functions `fWord`. -/
@[expose] noncomputable def feSimIdealExperiment {Msg Out : Type}
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (B : SelectiveFESimAdversaryOf Msg) (n : ℕ) : Experiment := do
  let (msg, st₀) ← B.commit n
  let (mpk, skNull, simSt₀) ← Sim.simSetup n
  let simOracle : Unit × List Bool → StateT Sim.SimState ProbComp (List Bool) :=
    fun req st => Sim.simKey n req.2 ((F n).eval req.2 msg) st
  let (st₁, simSt₁) ← ((B.preQuery n st₀ mpk skNull).runState simOracle).run simSt₀
  let (ct, simSt₂) ← Sim.simEncrypt n simSt₁ ((F n).eval (F n).null msg)
  let (guess, _) ← ((B.guess n st₁ ct).runState simOracle).run simSt₂
  return guess

/-- Single-message selective unbounded-simulator FE security (`FESelectiveSimSecure`, novel to this
library): there exists a stateful (computationally unbounded) simulator `Sim : FESimulator Out`
that sees only `F.eval f m` on queried functions and `F.eval F.null m` on the challenge message,
such that every uniform strict (oracle) PPT single-message adversary has negligible distinguishing
advantage between `feSimRealExperiment` and `feSimIdealExperiment`. Because `Sim` is not required to
be PPT, this notion is strictly weaker than PPT-simulator SIM-FE for one-way functionalities, while
still implying `FESelectiveINDCPA` for polynomial-time functionalities
(`FESelectiveSimSecure.feSelectiveINDCPA`) and failing for cleartext FE
(`not_feSelectiveSimSecure_cleartext`). -/
@[expose] def FESelectiveSimSecure {Msg Out : Type}
    (encMsg : Msg ↪ List Bool) (E : WordFE Msg Out) (F : WordFunctionality Msg Out) : Prop :=
  ∃ Sim : FESimulator Out,
    Game.Indistinguishable
      (fun B n => ProbComp.eval (feSimRealExperiment E F B n))
      (fun B n => ProbComp.eval (feSimIdealExperiment F Sim B n))
      (SelectiveFESimAdversaryOf.IsPPT encMsg)

/-- Saved stage-0 state carried by `SelectiveFEAdversaryOf.toSimAdversary`. -/
structure SelectiveToSimState₀ (Msg State₀ : Type) where
  /-- Committed challenge message pair. -/
  pair : MessagePair Msg
  /-- Underlying adversary's stage-0 state. -/
  inner : State₀

/-- Bit-string encoding of `SelectiveToSimState₀`. -/
enc_structure encSelectiveToSimState₀ (Msg : Type) (State₀ : Type)
    (encMsg : Msg ↪ List Bool) (encState₀ : State₀ ↪ List Bool) :
    SelectiveToSimState₀ Msg State₀ where
  pair : (encMessagePair encMsg),
  inner : encState₀

/-- Saved stage-1 state carried by `SelectiveFEAdversaryOf.toSimAdversary`. -/
structure SelectiveToSimState₁ (Msg State₁ : Type) where
  /-- Committed challenge message pair. -/
  pair : MessagePair Msg
  /-- `some st₁` when challenge admissibility held, `none` otherwise. -/
  inner? : Option State₁

/-- Bit-string encoding of `SelectiveToSimState₁`. -/
enc_structure encSelectiveToSimState₁ (Msg : Type) (State₁ : Type)
    (encMsg : Msg ↪ List Bool) (encState₁ : State₁ ↪ List Bool) :
    SelectiveToSimState₁ Msg State₁ where
  pair : (encMessagePair encMsg),
  inner? : (encOption encState₁)

/-- Stateless admissible-query filter forwarding `req` to the external key oracle iff `(F n).eval
req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁`, and otherwise returning `[]` without querying. -/
@[expose] def feAdmissibleFilterHandler {Msg Out : Type} [DecidableEq Out]
    (F : WordFunctionality Msg Out) (n : ℕ) (pair : MessagePair Msg)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  if decide ((F n).eval req.2 pair.msg₀ = (F n).eval req.2 pair.msg₁) then
    ProbOracleComp.query req
  else
    pure []

/-- Reduction turning a selective IND-CPA adversary `A` and bit `bit` into a single-message
simulation adversary `A.toSimAdversary valid encMsg F bit`. -/
@[expose] def SelectiveFEAdversaryOf.toSimAdversary {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (F : WordFunctionality Msg Out) (A : SelectiveFEAdversaryOf Msg) (bit : Bool) :
    SelectiveFESimAdversaryOf Msg where
  State₀ := SelectiveToSimState₀ Msg A.State₀
  encState₀ := encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀
  State₁ := SelectiveToSimState₁ Msg A.State₁
  encState₁ := encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁
  commit n := (fun out => (out.1.select bit, ⟨out.1, out.2⟩)) <$> A.commit n
  preQuery n st₀ mpk skNull :=
    if valid n mpk st₀.pair.msg₀ st₀.pair.msg₁ &&
        decide ((F n).eval (F n).null st₀.pair.msg₀ = (F n).eval (F n).null st₀.pair.msg₁) then
      (fun st₁ => ⟨st₀.pair, some st₁⟩) <$>
        ProbOracleComp.simulate (feAdmissibleFilterHandler F n st₀.pair)
          (A.preQuery n st₀.inner mpk skNull)
    else
      pure ⟨st₀.pair, none⟩
  guess n st₁ ct :=
    match st₁.inner? with
    | some inner =>
      ProbOracleComp.simulate (feAdmissibleFilterHandler F n st₁.pair)
        (A.guess n inner ct)
    | none => pure false

private theorem run_simulate_filter {Msg Out α : Type} [DecidableEq Out]
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (n : ℕ) (msk : List Bool)
    (pair : MessagePair Msg) (p : FunctionOracleComp Unit α) :
    (ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).run
        (fun req => (E n).keyGen msk req.2) =
      p.run (feSelectiveKeyOracle E F n msk pair) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext req
  unfold feAdmissibleFilterHandler feSelectiveKeyOracle
  split_ifs <;> simp

/-- In the real simulation experiment, `A.toSimAdversary` reproduces `feSelectiveExperiment`
identically. -/
theorem eval_feSimRealExperiment_toSimAdversary {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out)
    (A : SelectiveFEAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (feSimRealExperiment E F (A.toSimAdversary valid encMsg F bit) n) =
      ProbComp.eval (feSelectiveExperiment valid E F A bit n) := by
  simp only [feSimRealExperiment, feSelectiveExperiment, SelectiveFEAdversaryOf.toSimAdversary,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨pair, st₀⟩ => congrArg _ (funext fun ⟨mpk, msk⟩ => ?_))
  by_cases hok : (valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁)) = true
  · simp only [hok, ↓reduceIte, ProbOracleComp.run_map, run_simulate_filter,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]

private theorem eval_runState_simulate_filter_congr {Msg Out α : Type} [DecidableEq Out]
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out) (n : ℕ)
    (pair : MessagePair Msg) (p : FunctionOracleComp Unit α) (s : Sim.SimState) :
    ProbComp.eval (((ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).runState
        (fun req st => Sim.simKey n req.2 ((F n).eval req.2 pair.msg₀) st)).run s) =
      ProbComp.eval (((ProbOracleComp.simulate (feAdmissibleFilterHandler F n pair) p).runState
        (fun req st => Sim.simKey n req.2 ((F n).eval req.2 pair.msg₁) st)).run s) := by
  simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 1
  funext req st
  unfold feAdmissibleFilterHandler
  split_ifs with heq
  · simp only [decide_eq_true_eq] at heq
    simp [heq]
  · simp

/-- In the ideal simulation experiment, `A.toSimAdversary` yields the exact same output distribution
for `bit = false` and `bit = true` for every simulator `Sim`. -/
theorem eval_feSimIdealExperiment_toSimAdversary_false_eq_true {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    ProbComp.eval (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F false) n) =
      ProbComp.eval (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F true) n) := by
  simp only [feSimIdealExperiment, SelectiveFEAdversaryOf.toSimAdversary, MessagePair.select_false,
    MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ⟨pair, st₀⟩ => congrArg _ (funext fun ⟨mpk, skNull, simSt₀⟩ => ?_))
  by_cases hok : (valid n mpk pair.msg₀ pair.msg₁ &&
      decide ((F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁)) = true
  · have hnull : (F n).eval (F n).null pair.msg₀ = (F n).eval (F n).null pair.msg₁ :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
    simp only [hok, ↓reduceIte, ProbOracleComp.runState_map, StateT.run_map, ProbComp.eval_map]
    rw [hnull,
      eval_runState_simulate_filter_congr F Sim n pair (A.preQuery n st₀ mpk skNull) simSt₀]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ⟨st₁, simSt₁⟩ => congrArg _ (funext fun ⟨ct, simSt₂⟩ => ?_))
    rw [eval_runState_simulate_filter_congr F Sim n pair (A.guess n st₁ ct) simSt₂]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

/-- **Concrete `SIM → IND-CPA` advantage bound**: for any selective FE adversary `A` and any
simulator `Sim`, the selective IND-CPA advantage of `A` is bounded by the sum of the simulation
advantages of `A.toSimAdversary ... false` and `A.toSimAdversary ... true`. -/
theorem advantage_feSelectiveExperiment_le_sim {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (E : WordFE Msg Out) (F : WordFunctionality Msg Out) (Sim : FESimulator Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    Experiment.advantage (feSelectiveExperiment valid E F A false n)
        (feSelectiveExperiment valid E F A true n) ≤
      Experiment.advantage (feSimRealExperiment E F (A.toSimAdversary valid encMsg F false) n)
          (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F false) n) +
        Experiment.advantage (feSimRealExperiment E F (A.toSimAdversary valid encMsg F true) n)
          (feSimIdealExperiment F Sim (A.toSimAdversary valid encMsg F true) n) := by
  simp only [Experiment.advantage]
  rw [← eval_feSimRealExperiment_toSimAdversary valid encMsg E F A false n,
    ← eval_feSimRealExperiment_toSimAdversary valid encMsg E F A true n]
  game_trans using [le_rfl,
    eval_feSimIdealExperiment_toSimAdversary_false_eq_true valid encMsg F Sim A n, le_rfl]

/-- Input record for testing functionality agreement on a challenge pair: `(n, fnWord, pair)`. -/
structure FEAgreementInput (Msg : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Function identifier word. -/
  fnWord : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `FEAgreementInput Msg`. -/
enc_structure encFEAgreementInput (Msg : Type) (encMsg : Msg ↪ List Bool) :
    FEAgreementInput Msg where
  secParam : encUnary,
  fnWord : encBits,
  pair : (encMessagePair encMsg)

/-- Input record for testing selective challenge validity: `(n, mpk, pair)`. -/
structure FEValidInput (Msg : Type) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Master public key word. -/
  mpk : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `FEValidInput Msg`. -/
enc_structure encFEValidInput (Msg : Type) (encMsg : Msg ↪ List Bool) :
    FEValidInput Msg where
  secParam : encUnary,
  mpk : encBits,
  pair : (encMessagePair encMsg)

private theorem isOraclePPTOn_simulate_feAdmissibleFilter {Msg Out α β : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {F : WordFunctionality Msg Out}
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool)
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encIn encOut prog)
    {sec : α → ℕ} {pair : α → MessagePair Msg}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair encMsg)) :
    IsOraclePPTOn encIn encOut
      (fun a =>
        ProbOracleComp.simulate (feAdmissibleFilterHandler F (sec a) (pair a)) (prog a)) := by
  let encReq := encProd encIn (encProd encUnit encBits)
  have hmk : ComputableInPolyTime
      (fun p : α × (Unit × List Bool) =>
        let req := p.2
        (⟨sec p.1, req.2, pair p.1⟩ : FEAgreementInput Msg))
      encReq (encFEAgreementInput Msg encMsg) := by realize_ppt
  have hvalid : ComputableInPolyTime
      (fun p : α × (Unit × List Bool) =>
        let req := p.2
        decide ((F (sec p.1)).eval req.2 (pair p.1).msg₀ =
          (F (sec p.1)).eval req.2 (pair p.1).msg₁)) encReq encBool :=
    hevalEq.comp hmk
  exact (hprog.simulate_guardedQueries (operationEncoding := encUnit) (encode := Prod.snd)
    hvalid (by fun_prop)).congr fun _ _ _ _ => rfl

/-- Uniform strict (oracle) PPT certificate for `SelectiveFEAdversaryOf.toSimAdversary`. -/
theorem isPPT_selectiveToSimAdversary {Msg Out : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {F : WordFunctionality Msg Out}
    (hvalid : ComputableInPolyTime
      (fun x : FEValidInput Msg => valid x.secParam x.mpk x.pair.msg₀ x.pair.msg₁)
      (encFEValidInput Msg encMsg) encBool)
    (hnull : ComputableInPolyTime (fun n => (F n).null) encUnary encBits)
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool)
    {A : SelectiveFEAdversaryOf Msg} (hA : A.IsPPT encMsg) (bit : Bool) :
    (A.toSimAdversary valid encMsg F bit).IsPPT encMsg where
  commit := hA.commit.map <| by
    cases bit <;> simp only [MessagePair.select_false, MessagePair.select_true] <;> realize_ppt
  preQuery := by
    let Pre := FESelectivePreInput (SelectiveToSimState₀ Msg A.State₀)
    let encPre := encFESelectivePreInput (SelectiveToSimState₀ Msg A.State₀)
      (encSelectiveToSimState₀ Msg A.State₀ encMsg A.encState₀)
    have hpreRaw := hA.preQuery.preprocess (input := encPre)
      (prepare := fun x : Pre => ⟨x.secParam, x.state₀.inner, x.mpk, x.skNull⟩) (by fun_prop)
    have hsim := isOraclePPTOn_simulate_feAdmissibleFilter hevalEq hpreRaw
      (sec := fun x => x.secParam) (pair := fun x => x.state₀.pair) (by fun_prop) (by fun_prop)
    have hok1 : ComputableInPolyTime
        (fun x : Pre => (⟨x.secParam, x.mpk, x.state₀.pair⟩ : FEValidInput Msg))
        encPre (encFEValidInput Msg encMsg) := by fun_prop
    have hok2 : ComputableInPolyTime
        (fun x : Pre => (⟨x.secParam, (F x.secParam).null, x.state₀.pair⟩ : FEAgreementInput Msg))
        encPre (encFEAgreementInput Msg encMsg) := by realize_ppt
    have hok := (hvalid.comp hok1).bool_and' (hevalEq.comp hok2)
    have hbranch := hsim.map_with (f := fun x st₁ =>
      (⟨x.state₀.pair, some st₁⟩ : SelectiveToSimState₁ Msg A.State₁)) (by fun_prop)
    have hnone : IsOraclePPTOn (Operation := Unit) encPre
        (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁)
        (fun x => pure ⟨x.state₀.pair, none⟩) := by realize_ppt
    exact (IsOraclePPTOn.cond hok hbranch hnone).congr fun _ _ _ _ => rfl
  guess := by
    let encG := encFEGuessInput (SelectiveToSimState₁ Msg A.State₁)
      (encSelectiveToSimState₁ Msg A.State₁ encMsg A.encState₁)
    have hguessRaw := hA.guess.preprocess (input := encProd encG A.encState₁)
      (prepare := fun p : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) × A.State₁ =>
        (⟨p.1.secParam, p.2, p.1.ct⟩ : FEGuessInput A.State₁)) (by fun_prop)
    have hsim := isOraclePPTOn_simulate_feAdmissibleFilter hevalEq hguessRaw
      (sec := fun p => p.1.secParam) (pair := fun p => p.1.state.pair) (by fun_prop) (by fun_prop)
    have hnone : IsOraclePPTOn (Operation := Unit) encG encBool (fun _ => pure false) := by
      realize_ppt
    have hopt := IsOraclePPTOn.optionElim
      (opt := fun x : FEGuessInput (SelectiveToSimState₁ Msg A.State₁) => x.state.inner?)
      (onSome := fun (x : FEGuessInput (SelectiveToSimState₁ Msg A.State₁)) (st₁ : A.State₁) =>
        ProbOracleComp.simulate (feAdmissibleFilterHandler F x.secParam x.state.pair)
          (A.guess x.secParam st₁ x.ct))
      (by fun_prop) hnone hsim
    exact hopt.congr fun x _ _ _ => by
      cases h : x.state.inner? <;> simp [SelectiveFEAdversaryOf.toSimAdversary, h]

/-- Original implication step: single-message selective simulation security (`FESelectiveSimSecure`)
implies selective IND-CPA security (`FESelectiveINDCPA`) whenever challenge validity, the null
function identifier, and functionality-equality tests are polynomial-time computable. -/
theorem FESelectiveSimSecure.feSelectiveINDCPA {Msg Out : Type} [DecidableEq Out]
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {E : WordFE Msg Out} {F : WordFunctionality Msg Out}
    (hsim : FESelectiveSimSecure encMsg E F)
    (hvalid : ComputableInPolyTime
      (fun x : FEValidInput Msg => valid x.secParam x.mpk x.pair.msg₀ x.pair.msg₁)
      (encFEValidInput Msg encMsg) encBool)
    (hnull : ComputableInPolyTime (fun n => (F n).null) encUnary encBits)
    (hevalEq : ComputableInPolyTime
      (fun x : FEAgreementInput Msg =>
        decide ((F x.secParam).eval x.fnWord x.pair.msg₀ =
          (F x.secParam).eval x.fnWord x.pair.msg₁))
      (encFEAgreementInput Msg encMsg) encBool) :
    FESelectiveINDCPA valid encMsg E F := by
  obtain ⟨Sim, hSim⟩ := hsim
  intro A hA
  have h₀ := hSim _ (isPPT_selectiveToSimAdversary hvalid hnull hevalEq hA false)
  have h₁ := hSim _ (isPPT_selectiveToSimAdversary hvalid hnull hevalEq hA true)
  negligible using fun n => advantage_feSelectiveExperiment_le_sim valid encMsg E F Sim A n

/-- Uniform strict oracle-PPT certificate for an oracle computation that makes a single constant
word query `((), q)` (ignoring its reply) and then returns a deterministic polynomial-time output
`out x`. Shared across the negative-attack adversary witnesses in FE, IPFE, ABE, and Broadcast
Encryption. -/
theorem isOraclePPTOn_constQuery_ignore {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (q : List Bool) {out : α → β}
    (hout : ComputableInPolyTime out encIn encOut) :
    IsOraclePPTOn (Operation := Unit) encIn encOut fun x => do
      let _ ← ProbOracleComp.query ((), q)
      return out x := by
  have hq : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun _ => List.take 0 <$> ProbOracleComp.query ((), q)) :=
    IsOraclePPTOn.query_take () (.const q) (.const 0)
  exact (hq.map_with (f := fun x _ => out x) (by fun_prop)).congr fun _ _ _ _ => by
    simp [ProbOracleComp.runWith_map]

/-! ### Negative attack, admissibility boundary, and non-vacuity witnesses -/

/-- Constant-zero null functionality over Boolean messages: `F.eval [] m = some false` (so `false`
and `true` are admissible) and `some m` on any non-empty identifier. -/
@[expose] def boolConstNullFunctionality : WordFunctionality Bool Bool := fun _ =>
  { eval := fun f m => if f = [] then some false else some m, null := [] }

/-- Word-level cleartext FE scheme for Boolean messages: encryption outputs `[m]`. -/
@[expose] def cleartextBoolWordFE : WordFE Bool Bool := fun _ =>
  { setup := pure ([], []), keyGen := fun _ f => pure f, encrypt := fun _ m => pure [m],
    decrypt := fun f c => match c with | [m] => if f = [] then some false else some m | _ => none }

/-- Adaptive attack adversary breaking `cleartextBoolWordFE` without making any key queries. -/
@[expose] def cleartextBoolAdversary : FEAdversaryOf Bool where
  State := Unit
  encState := encUnit
  choose _ _ _ := pure (⟨false, true⟩, ())
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_cleartextBoolAdversary : cleartextBoolAdversary.IsPPT encBool where
  choose := by realize_ppt [cleartextBoolAdversary]
  guess := by realize_ppt [cleartextBoolAdversary]

/-- **Negative attack witness for adaptive FE IND-CPA**: `cleartextBoolAdversary` breaks
`cleartextBoolWordFE` with exact advantage `1`. -/
theorem cleartext_feAdaptive_advantage_eq_one (n : ℕ) :
    Experiment.advantage
      (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolAdversary false n)
      (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolAdversary true n) = 1 := by
  simp [Experiment.advantage, feAdaptiveExperiment, cleartextBoolWordFE,
    boolConstNullFunctionality, cleartextBoolAdversary, FE.Functionality.admissible,
    Game.succProbability]

/-- `cleartextBoolWordFE` is NOT adaptively IND-CPA secure for `boolConstNullFunctionality`. -/
theorem not_feAdaptiveINDCPA_cleartext :
    ¬ FEAdaptiveINDCPA (fun _ _ _ _ => true) encBool cleartextBoolWordFE
        boolConstNullFunctionality := fun h =>
  not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h cleartextBoolAdversary isPPT_cleartextBoolAdversary).congr
      cleartext_feAdaptive_advantage_eq_one)

/-- Adaptive FE adversary making the inadmissible key query `[true]` (on which
`boolConstNullFunctionality` separates `false` from `true`), used to verify that
`feAdaptiveExperiment` voids inadmissible runs to `false`. -/
@[expose] def inadmissibleQueryBoolAdversary : FEAdversaryOf Bool where
  State := Unit
  encState := encUnit
  choose _ _ _ := do
    let _ ← ProbOracleComp.query ((), [true])
    return (⟨false, true⟩, ())
  guess _ _ _ := pure true

/-- `inadmissibleQueryBoolAdversary` is uniform strict oracle PPT. -/
theorem isPPT_inadmissibleQueryBoolAdversary :
    inadmissibleQueryBoolAdversary.IsPPT encBool where
  choose := isOraclePPTOn_constQuery_ignore [true] (.const ((⟨false, true⟩ : MessagePair Bool), ()))
  guess := by realize_ppt [inadmissibleQueryBoolAdversary]

/-- **Admissibility boundary witness for `feAdaptiveExperiment`**: querying the distinguishing
identifier `[true]` causes `feAdaptiveExperiment` to output `PMF.pure false` in both worlds,
yielding exact advantage `0`. -/
theorem eval_feAdaptiveExperiment_inadmissibleQuery_eq_pure_false (bit : Bool) (n : ℕ) :
    ProbComp.eval (feAdaptiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
      boolConstNullFunctionality inadmissibleQueryBoolAdversary bit n) = PMF.pure false := by
  simp only [feAdaptiveExperiment, cleartextBoolWordFE, boolConstNullFunctionality,
    inadmissibleQueryBoolAdversary, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run]
  simp only [pure_bind, FE.Functionality.admissible]
  rfl

private def cleartextBoolSelectiveAdversary : SelectiveFEAdversaryOf Bool where
  State₀ := Unit
  encState₀ := encUnit
  State₁ := Unit
  encState₁ := encUnit
  commit _ := pure (⟨false, true⟩, ())
  preQuery _ _ _ _ := pure ()
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_cleartextBoolSelectiveAdversary :
    cleartextBoolSelectiveAdversary.IsPPT encBool where
  commit := by realize_ppt [cleartextBoolSelectiveAdversary]
  preQuery := by realize_ppt [cleartextBoolSelectiveAdversary]
  guess := by realize_ppt [cleartextBoolSelectiveAdversary]

/-- **Negative attack witness for `FESelectiveSimSecure`**: `cleartextBoolWordFE` is not
simulation-secure for `boolConstNullFunctionality`. -/
theorem not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality := by
  intro hsim
  have hind := hsim.feSelectiveINDCPA (valid := fun _ _ _ _ => true)
    (by realize_ppt) (by realize_ppt [boolConstNullFunctionality])
    (by
      have hconst : ComputableInPolyTime
          (fun x : FEAgreementInput Bool =>
            decide (x.fnWord = [] ∨ x.pair.msg₀ = x.pair.msg₁))
          (encFEAgreementInput Bool encBool) encBool := by realize_ppt
      refine ComputableInPolyTime.of_enc_eq hconst fun x => ?_
      simp only [boolConstNullFunctionality]
      split_ifs with h <;> simp [h])
  have hneg := hind cleartextBoolSelectiveAdversary isPPT_cleartextBoolSelectiveAdversary
  have hone : ∀ n, Game.advantage
      (ProbComp.eval (feSelectiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolSelectiveAdversary false n))
      (ProbComp.eval (feSelectiveExperiment (fun _ _ _ _ => true) cleartextBoolWordFE
        boolConstNullFunctionality cleartextBoolSelectiveAdversary true n)) = 1 := fun n => by
    simp [feSelectiveExperiment, cleartextBoolWordFE, boolConstNullFunctionality,
      cleartextBoolSelectiveAdversary, Game.succProbability]
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) (hneg.congr hone)

/-- Trivial constant-ciphertext FE scheme (non-vacuity witness achieving advantage `0 < 1`). -/
@[expose] def constWordFE {Msg Out : Type} : WordFE Msg Out := fun _ =>
  { setup := pure ([], []), keyGen := fun _ _ => pure [], encrypt := fun _ _ => pure [],
    decrypt := fun _ _ => none }

/-- **Non-vacuity witness for adaptive FE IND-CPA**: `constWordFE` achieves exact advantage `0`
against every adaptive adversary `A`. -/
theorem constFE_adaptive_advantage_eq_zero {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (F : WordFunctionality Msg Out)
    (A : FEAdversaryOf Msg) (n : ℕ) :
    Experiment.advantage (feAdaptiveExperiment valid constWordFE F A false n)
      (feAdaptiveExperiment valid constWordFE F A true n) = 0 := by
  simp [Experiment.advantage, feAdaptiveExperiment, constWordFE]

/-- `constWordFE` satisfies asymptotic `FEAdaptiveINDCPA`. -/
theorem feAdaptiveINDCPA_constWordFE {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (F : WordFunctionality Msg Out) :
    FEAdaptiveINDCPA valid encMsg constWordFE F := fun A _ =>
  negligible_zero.congr fun n => (constFE_adaptive_advantage_eq_zero valid F A n).symm

/-- **Non-vacuity witness for selective FE IND-CPA**: `constWordFE` achieves exact advantage
`0 < 1` against every selective adversary `A`. -/
theorem constFE_selective_advantage_eq_zero {Msg Out : Type} [DecidableEq Out]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (F : WordFunctionality Msg Out)
    (A : SelectiveFEAdversaryOf Msg) (n : ℕ) :
    Experiment.advantage (feSelectiveExperiment valid constWordFE F A false n)
      (feSelectiveExperiment valid constWordFE F A true n) = 0 := by
  simp [Experiment.advantage, feSelectiveExperiment, constWordFE]

private def constFESimulator {Out : Type} : FESimulator Out where
  SimState := Unit
  simSetup _ := pure ([], [], ())
  simKey _ _ _ _ := pure ([], ())
  simEncrypt _ _ _ := pure ([], ())

private theorem runState_pure_nil {α : Type} (p : FunctionOracleComp Unit α) :
    (p.runState fun (_ : Unit × List Bool) (_ : Unit) => pure ([], ())).run () =
      (·, ()) <$> p.run (fun _ => pure []) := by
  have horacle : (fun (_ : Unit × List Bool) (_ : Unit) =>
        (pure ([], ()) : ProbComp (List Bool × Unit))) =
      (fun _ => StateT.lift (pure ([] : List Bool))) := by
    funext _ st
    cases st
    simp [StateT.lift]
  rw [horacle, ProbOracleComp.runState_lift]

/-- **Positive non-vacuity witness for `FESelectiveSimSecure`**: `constWordFE` satisfies
`FESelectiveSimSecure` with exact simulation advantage `0 < 1` via `constFESimulator`. -/
theorem feSelectiveSimSecure_constWordFE {Msg Out : Type}
    (encMsg : Msg ↪ List Bool) (F : WordFunctionality Msg Out) :
    FESelectiveSimSecure encMsg constWordFE F := by
  refine ⟨constFESimulator, fun B _ => ?_⟩
  refine negligible_zero.congr fun n => ?_
  have heq : ProbComp.eval (feSimIdealExperiment F constFESimulator B n) =
      ProbComp.eval (feSimRealExperiment constWordFE F B n) := by
    simp only [feSimIdealExperiment, feSimRealExperiment, constWordFE, constFESimulator,
      runState_pure_nil, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
      PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_pure]
  dsimp only
  rw [heq, Game.advantage_self]

end Cslib.Crypto.AdvancedEnc
