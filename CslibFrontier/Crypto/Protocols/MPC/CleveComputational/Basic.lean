/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith

/-!
# Computational Model and PPT Aborting Strategies for Cleve's Coin-Flipping Bound

This module defines the two-party computational bit-selection model of [Cleve1986]
(Sections 2.1–2.2, pp. 364–367), constructs the explicit fail-stop aborting strategies
(`cleveFaultyA`, `cleveFaultyB`), and certifies their uniform strict polynomial-time efficiency
(`FaultyParty.IsPPT`) directly from the protocol's certificate (`BitSelectionScheme.IsPPT`).

## Model and comparison with [Cleve1986]

A `BitSelectionScheme` specifies a unary polynomial-time round count `rounds : ℕ → ℕ` and two
interactive parties `partyA`, `partyB : InteractiveParty`, each carrying a typed internal state
`State` with an explicit word encoding `encState : State ↪ List Bool`, probabilistic
initialization `init n`, deterministic `send n j st`, deterministic `recv n j st msg`, and final
output bit `output n st`. `execRounds` runs `rounds n` full two-way rounds (`partyA → partyB`,
then `partyB → partyA`). Quitting sends the canonical empty word `[]` in all subsequent rounds
(modeling the all-zero quit convention of [Cleve1986], Section 2.2, p. 365).

`InteractiveParty.IsPPT` requires `IsPPTOn encUnary encState init`, uniform `ComputableInPolyTime`
for `send`, `recv`, and `output` on the `enc_structure`-encoded record inputs, and a polynomially
bounded per-round state/message growth bound `(C, g)`: `send` increases encoded state length by at
most `g n` and emits messages of length at most `g n`, while `recv` on any incoming message `msg`
increases encoded state length by at most `C * msg.length + g n` (matching an interactive Turing
machine whose total state and work per round remain polynomially bounded across all rounds,
certified by `execRounds_encState_length_le`).

A `FaultyParty` is a uniform interactive party parameterized by typed advice `adv : Advice` with
encoding `encAdvice : Advice ↪ List Bool`. `BitSelectionScheme.IsSecure` requires that for every
uniform PPT `FaultyParty` and every `PolynomiallyBounded` advice-length bound `B`, there is a
single `Negligible` function bounding the honest party's bias from `1 / 2` across all `n` and all
advice words of length `≤ B n` (capturing the polynomial-time non-uniform faulty processors of
[Cleve1986], Section 2.1, p. 365, via uniform PPT machines with polynomial-length advice).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.PartySendInput`, `.PartyRecvInput`,
  `.PartyOutputInput`, `.AbortAdvice`, `.FaultyState` (with structure encodings
  `encPartySendInput`, `encPartyRecvInput`, `encPartyOutputInput`, `encAbortAdvice`,
  `encFaultyState`): encoded record inputs and state for interactive and aborting parties.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.InteractiveParty`, `.FaultyParty`,
  `.BitSelectionScheme`: computational two-party bit-selection schemes and parameterized faulty
  processors.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.InteractiveParty.IsPPT`, `.FaultyParty.IsPPT`,
  `.BitSelectionScheme.IsPPT`: uniform strict PPT certificates.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.execRounds`, `.execInteractive`,
  `.BitSelectionScheme.honestRun`, `.IsEpsConsistent`, `.biasAgainstA`, `.biasAgainstB`,
  `.IsSecure`: interactive execution, `ε`-consistency, bias against an honest party, and
  computational security against uniform PPT faulty parties with polynomial-length advice.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.localDefaultRunA`, `.localDefaultRunB`,
  `.cleveFaultyWith`, `.cleveFaultyA`, `.cleveFaultyB`: explicit causal default-output simulators
  and computational fail-stop aborting strategies.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.execRounds_encState_length_le`: polynomial
  per-round encoded state-size bound across interactive executions of two `IsPPT` parties.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.length_encAbortAdvice`: exact encoded advice length
  `2 * adv.target + 5`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.isPPT_cleveFaultyA`, `.isPPT_cleveFaultyB`:
  uniform `FaultyParty.IsPPT` certificates for Cleve's aborting strategies derived from
  `BitSelectionScheme.IsPPT`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2, pp. 364–367.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Encoded input and state structures -/

/-- Input record for a party's `send` transition: unary security parameter, unary round index,
and current internal state. -/
structure PartySendInput (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Zero-based full-round index `j`. -/
  round : ℕ
  /-- Current local party state. -/
  state : State

/-- Input record for a party's `recv` transition: unary security parameter, unary round index,
current internal state, and incoming message bitstring. -/
structure PartyRecvInput (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Zero-based full-round index `j`. -/
  round : ℕ
  /-- Current local party state. -/
  state : State
  /-- Incoming message word (`[]` models a quit message). -/
  msg : List Bool

/-- Input record for a party's final `output` map: unary security parameter and final state. -/
structure PartyOutputInput (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Final local party state. -/
  state : State

/-- Advice specifying one of Cleve's `4 * r(n) + 1` fail-stop strategies: either an initial quit
before round `0` (`isCond = false`), or a conditional abort at full round `target` comparing the
local default bit against `trigger` (`isCond = true`). -/
structure AbortAdvice where
  /-- `false` for initial quit from round `0`; `true` for conditional abort at `target`. -/
  isCond : Bool
  /-- Target full-round index (`0 ≤ target < rounds n` for conditional aborts). -/
  target : ℕ
  /-- Trigger bit compared against the locally simulated default output. -/
  trigger : Bool

/-- Internal state of Cleve's fail-stop wrapper around an honest party with state type `State`:
stores the strategy advice, a `quit` flag, and the underlying honest state (placed last so it is
unframed in `encFaultyState`). -/
structure FaultyState (State : Type) where
  /-- Fail-stop strategy advice supplied at initialization. -/
  advice : AbortAdvice
  /-- Whether the faulty party has already quit and must output `[]` in all further rounds. -/
  quit : Bool
  /-- Underlying honest party state. -/
  honestState : State

noncomputable section

/-- Encoding of `PartySendInput State`: unary `secParam`, unary `round`, and `encState state`. -/
enc_structure encPartySendInput (State : Type) (encState : State ↪ List Bool) :
    PartySendInput State where
  secParam : encUnary, round : encUnary, state : encState

/-- Encoding of `PartyRecvInput State`: unary `secParam`, unary `round`, `encState state`, and
raw bitstring `msg`. -/
enc_structure encPartyRecvInput (State : Type) (encState : State ↪ List Bool) :
    PartyRecvInput State where
  secParam : encUnary, round : encUnary, state : encState, msg : encBits

/-- Encoding of `PartyOutputInput State`: unary `secParam` paired with `encState state`. -/
enc_structure encPartyOutputInput (State : Type) (encState : State ↪ List Bool) :
    PartyOutputInput State where
  secParam : encUnary, state : encState

/-- Encoding of `AbortAdvice`: framed `isCond : Bool`, framed unary `target : ℕ`, and unframed
`trigger : Bool`. -/
enc_structure encAbortAdvice : AbortAdvice where
  isCond : encBool, target : encUnary, trigger : encBool

/-- Encoding of `FaultyState State`: framed `encAbortAdvice`, framed `quit : Bool`, and unframed
`encState honestState`. -/
enc_structure encFaultyState (State : Type) (encState : State ↪ List Bool) :
    FaultyState State where
  advice : encAbortAdvice, quit : encBool, honestState : encState

end

/-- Exact encoded bit-length of `AbortAdvice`: `2 * adv.target + 5`. -/
theorem length_encAbortAdvice (adv : AbortAdvice) :
    (encAbortAdvice adv).length = 2 * adv.target + 5 := by
  enc_len [encAbortAdvice_apply]

/-! ### Interactive parties, bit-selection schemes, and PPT certificates -/

/-- A stateful interactive party in a synchronous two-party bit-selection scheme. -/
structure InteractiveParty where
  /-- Type of the party's internal state. -/
  State : Type
  /-- Canonical bitstring encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Probabilistic initialization sampling the party's initial state on security parameter `n`. -/
  init : ℕ → ProbComp State
  /-- Deterministic round-`j` send step returning `(nextState, outgoingMessage)`. -/
  send : ℕ → ℕ → State → State × List Bool
  /-- Deterministic round-`j` receive step absorbing an incoming message into the state. -/
  recv : ℕ → ℕ → State → List Bool → State
  /-- Deterministic final output bit extracted after the last round. -/
  output : ℕ → State → Bool

/-- Uniform strict PPT certificate for an `InteractiveParty`: `init` is `IsPPTOn`, `send`/`recv`/
`output` are uniformly `ComputableInPolyTime`, `send` increases encoded state length by at most
`g n` and outputs messages of length at most `g n`, and `recv` on any incoming message `msg`
increases encoded state length by at most `C * msg.length + g n` for a fixed constant `C` and
polynomially bounded `g`. -/
structure InteractiveParty.IsPPT (P : InteractiveParty) : Prop where
  /-- Initialization is uniform strict PPT in unary `n`. -/
  init_ppt : IsPPTOn encUnary P.encState P.init
  /-- Send transition is uniformly polynomial-time. -/
  send_poly : ComputableInPolyTime (fun x => P.send x.secParam x.round x.state)
    (encPartySendInput P.State P.encState) (encProd P.encState encBits)
  /-- Receive transition is uniformly polynomial-time. -/
  recv_poly : ComputableInPolyTime (fun x => P.recv x.secParam x.round x.state x.msg)
    (encPartyRecvInput P.State P.encState) P.encState
  /-- Output extraction is uniformly polynomial-time. -/
  output_poly : ComputableInPolyTime (fun x => P.output x.secParam x.state)
    (encPartyOutputInput P.State P.encState) encBool
  /-- Per-round state-size and outgoing message-length bounds across all incoming messages `msg`. -/
  state_growth : ∃ (C : ℕ) (g : ℕ → ℕ), PolynomiallyBounded g ∧
    (∀ n j st, (P.encState (P.send n j st).1).length ≤ (P.encState st).length + g n) ∧
    (∀ n j st, (P.send n j st).2.length ≤ g n) ∧
    (∀ n j st msg, (P.encState (P.recv n j st msg)).length ≤
      (P.encState st).length + C * msg.length + g n)

/-- A uniform faulty-party family parameterized by typed advice `adv : Advice`. -/
structure FaultyParty where
  /-- Advice type parameterizing the faulty strategy at each security parameter. -/
  Advice : Type
  /-- Bitstring encoding of advice words. -/
  encAdvice : Advice ↪ List Bool
  /-- Type of the faulty party's internal state. -/
  State : Type
  /-- Canonical bitstring encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Probabilistic initialization given security parameter `n` and advice `adv`. -/
  init : ℕ → Advice → ProbComp State
  /-- Deterministic round-`j` send step. -/
  send : ℕ → ℕ → State → State × List Bool
  /-- Deterministic round-`j` receive step. -/
  recv : ℕ → ℕ → State → List Bool → State
  /-- Deterministic final output bit. -/
  output : ℕ → State → Bool

/-- Instantiate a parameterized `FaultyParty` at fixed advice `adv` as an `InteractiveParty`. -/
@[expose] def FaultyParty.withAdvice (F : FaultyParty) (adv : F.Advice) : InteractiveParty where
  State := F.State
  encState := F.encState
  init n := F.init n adv
  send := F.send
  recv := F.recv
  output := F.output

/-- Uniform strict PPT certificate for a `FaultyParty`: one uniform machine handles every `n` and
every advice word `adv`, with polynomially bounded per-round state growth and outgoing message
length across all incoming messages `msg`. -/
structure FaultyParty.IsPPT (F : FaultyParty) : Prop where
  /-- Initialization is uniform strict PPT in `(1ⁿ, encAdvice adv)`. -/
  init_ppt : IsPPTOn (encProd encUnary F.encAdvice) F.encState (fun p => F.init p.1 p.2)
  /-- Send transition is uniformly polynomial-time. -/
  send_poly : ComputableInPolyTime (fun x => F.send x.secParam x.round x.state)
    (encPartySendInput F.State F.encState) (encProd F.encState encBits)
  /-- Receive transition is uniformly polynomial-time. -/
  recv_poly : ComputableInPolyTime (fun x => F.recv x.secParam x.round x.state x.msg)
    (encPartyRecvInput F.State F.encState) F.encState
  /-- Output extraction is uniformly polynomial-time. -/
  output_poly : ComputableInPolyTime (fun x => F.output x.secParam x.state)
    (encPartyOutputInput F.State F.encState) encBool
  /-- Per-round state-size and outgoing message-length bounds across all incoming messages `msg`. -/
  state_growth : ∃ (C : ℕ) (g : ℕ → ℕ), PolynomiallyBounded g ∧
    (∀ n j st, (F.encState (F.send n j st).1).length ≤ (F.encState st).length + g n) ∧
    (∀ n j st, (F.send n j st).2.length ≤ g n) ∧
    (∀ n j st msg, (F.encState (F.recv n j st msg)).length ≤
      (F.encState st).length + C * msg.length + g n)

/-- A two-party computational bit-selection scheme ([Cleve1986], Section 2.1, pp. 364–365). -/
structure BitSelectionScheme where
  /-- Number of full two-way rounds `r(n)` at security parameter `n`. -/
  rounds : ℕ → ℕ
  /-- Honest processor `A`. -/
  partyA : InteractiveParty
  /-- Honest processor `B`. -/
  partyB : InteractiveParty

/-- A `BitSelectionScheme` is uniform PPT when `rounds` is unary polynomial-time and both honest
parties are uniform strict PPT. -/
structure BitSelectionScheme.IsPPT (S : BitSelectionScheme) : Prop where
  /-- Round count `r(n)` is computable in polynomial time in unary. -/
  rounds_poly : ComputableInPolyTime S.rounds encUnary encUnary
  /-- Party `A` is uniform strict PPT. -/
  partyA_ppt : S.partyA.IsPPT
  /-- Party `B` is uniform strict PPT. -/
  partyB_ppt : S.partyB.IsPPT

/-! ### Interactive execution, consistency, bias, and security -/

/-- Deterministically execute `rem` full two-way rounds (`A → B`, then `B → A`) starting from
round index `start`. -/
@[expose] def execRounds (A B : InteractiveParty) (n : ℕ) :
    ℕ → ℕ → A.State → B.State → A.State × B.State
  | _, 0, stA, stB => (stA, stB)
  | j, k + 1, stA, stB =>
    let (stA₁, msgAB) := A.send n j stA
    let stB₁ := B.recv n j stB msgAB
    let (stB₂, msgBA) := B.send n j stB₁
    let stA₂ := A.recv n j stA₁ msgBA
    execRounds A B n (j + 1) k stA₂ stB₂

/-- Full interactive execution of `A` and `B` for `r` two-way rounds at security parameter `n`,
returning `(outA, outB)`. -/
@[expose] def execInteractive (A B : InteractiveParty) (r n : ℕ) : ProbComp (Bool × Bool) := do
  let stA ← A.init n
  let stB ← B.init n
  let (finA, finB) := execRounds A B n 0 r stA stB
  pure (A.output n finA, B.output n finB)

/-- **Polynomial interactive state-size bound:** when both `A` and `B` satisfy
`InteractiveParty.IsPPT`, there is a single polynomially bounded per-round growth rate `h` such that
`rem` full rounds of `execRounds A B` increase each party's encoded state length by at most
`rem * h n`. This rules out super-polynomial state blowup across multi-round executions. -/
theorem execRounds_encState_length_le {A B : InteractiveParty} (hA : A.IsPPT) (hB : B.IsPPT) :
    ∃ h : ℕ → ℕ, PolynomiallyBounded h ∧ ∀ n start rem stA stB,
      (A.encState (execRounds A B n start rem stA stB).1).length ≤
        (A.encState stA).length + rem * h n ∧
      (B.encState (execRounds A B n start rem stA stB).2).length ≤
        (B.encState stB).length + rem * h n := by
  obtain ⟨cA, gA, hgA, hAs, hAm, hAr⟩ := hA.state_growth
  obtain ⟨cB, gB, hgB, hBs, hBm, hBr⟩ := hB.state_growth
  let h : ℕ → ℕ := fun n => (cA + 2) * gB n + (cB + 2) * gA n
  refine ⟨h, by dsimp [h]; fun_prop, fun n start rem => ?_⟩
  induction rem generalizing start with
  | zero =>
    intro stA stB
    simp [execRounds]
  | succ rem ih =>
    intro stA stB
    simp only [execRounds]
    set stA₁ := (A.send n start stA).1
    set msgAB := (A.send n start stA).2
    set stB₁ := B.recv n start stB msgAB
    set stB₂ := (B.send n start stB₁).1
    set msgBA := (B.send n start stB₁).2
    set stA₂ := A.recv n start stA₁ msgBA
    have h1 := hAs n start stA
    have h2 := hAm n start stA
    have h3 := hBr n start stB msgAB
    have h4 := hBs n start stB₁
    have h5 := hBm n start stB₁
    have h6 := hAr n start stA₁ msgBA
    have hstepA : (A.encState stA₂).length ≤ (A.encState stA).length + h n := by
      have hm : cA * msgBA.length ≤ cA * gB n := Nat.mul_le_mul_left cA h5
      dsimp only [h]
      nlinarith
    have hstepB : (B.encState stB₂).length ≤ (B.encState stB).length + h n := by
      have hm : cB * msgAB.length ≤ cB * gA n := Nat.mul_le_mul_left cB h2
      dsimp only [h]
      nlinarith
    obtain ⟨ihA, ihB⟩ := ih (start + 1) stA₂ stB₂
    have hmul : (rem + 1) * h n = h n + rem * h n := by ring
    exact ⟨by omega, by omega⟩

/-- Honest execution of `S` at security parameter `n`. -/
@[expose] def BitSelectionScheme.honestRun (S : BitSelectionScheme) (n : ℕ) :
    ProbComp (Bool × Bool) :=
  execInteractive S.partyA S.partyB (S.rounds n) n

/-- `ε`-consistency of a two-party bit-selection scheme ([Cleve1986], Section 2.1, p. 365):
at every security parameter `n`, `Pr[a = b] ≥ 1 / 2 + ε`. -/
@[expose] def BitSelectionScheme.IsEpsConsistent (S : BitSelectionScheme) (ε : ℝ) : Prop :=
  ∀ n, 1 / 2 + ε ≤
    (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal

/-- Bias of honest party `B`'s output from `1 / 2` when party `A` is replaced by `F.withAdvice adv`
at security parameter `n`. -/
@[expose] noncomputable def BitSelectionScheme.biasAgainstA (S : BitSelectionScheme)
    (F : FaultyParty) (adv : F.Advice) (n : ℕ) : ℝ :=
  |(((ProbComp.eval (execInteractive (F.withAdvice adv) S.partyB (S.rounds n) n)).map
    Prod.snd) true).toReal - 1 / 2|

/-- Bias of honest party `A`'s output from `1 / 2` when party `B` is replaced by `F.withAdvice adv`
at security parameter `n`. -/
@[expose] noncomputable def BitSelectionScheme.biasAgainstB (S : BitSelectionScheme)
    (F : FaultyParty) (adv : F.Advice) (n : ℕ) : ℝ :=
  |(((ProbComp.eval (execInteractive S.partyA (F.withAdvice adv) (S.rounds n) n)).map
    Prod.fst) true).toReal - 1 / 2|

/-- Computational security of a two-party bit-selection scheme ([Cleve1986], Section 2.1, p. 365):
for every uniform PPT `FaultyParty` and every polynomially bounded advice length `B`, there exists
a `Negligible` function bounding the honest party's bias from `1 / 2` across all `n` and all advice
words of encoded length `≤ B n`. -/
@[expose] def BitSelectionScheme.IsSecure (S : BitSelectionScheme) : Prop :=
  ∀ (F : FaultyParty), F.IsPPT → ∀ (B : ℕ → ℕ), PolynomiallyBounded B →
    ∃ f : ℕ → ℝ≥0, Negligible f ∧
      ∀ n (adv : F.Advice), (F.encAdvice adv).length ≤ B n →
        S.biasAgainstA F adv n ≤ (f n : ℝ) ∧ S.biasAgainstB F adv n ≤ (f n : ℝ)

/-! ### Explicit computational aborting strategies -/

/-- Causal local simulation of party `A`'s final state when `B` quits from round `start` onwards
for `rem` remaining full rounds (feeding `[]` as `B`'s messages). -/
@[expose] def localDefaultRunA (A : InteractiveParty) (n : ℕ) :
    ℕ → ℕ → A.State → A.State
  | _, 0, st => st
  | j, rem + 1, st =>
    localDefaultRunA A n (j + 1) rem (A.recv n j (A.send n j st).1 [])

/-- Causal local simulation of party `B`'s final state when `A` quits from round `start` onwards
for `rem` remaining full rounds (feeding `[]` as `A`'s messages). -/
@[expose] def localDefaultRunB (B : InteractiveParty) (n : ℕ) :
    ℕ → ℕ → B.State → B.State
  | _, 0, st => st
  | j, rem + 1, st =>
    localDefaultRunB B n (j + 1) rem (B.send n j (B.recv n j st [])).1

/-- Generic fail-stop wrapper around honest party `P` using causal decision bit `dec n j st` at
target round `j` to decide whether to quit before or after sending message `j`. -/
@[expose] def cleveFaultyWith (P : InteractiveParty) (dec : ℕ → ℕ → P.State → Bool) :
    FaultyParty where
  Advice := AbortAdvice
  encAdvice := encAbortAdvice
  State := FaultyState P.State
  encState := encFaultyState P.State P.encState
  init n adv := (fun st => ⟨adv, !adv.isCond, st⟩) <$> P.init n
  send n j st :=
    if st.quit then (st, [])
    else if j == st.advice.target then
      if dec n j st.honestState == st.advice.trigger then
        (⟨st.advice, true, st.honestState⟩, [])
      else
        let (st', msg) := P.send n j st.honestState
        (⟨st.advice, true, st'⟩, msg)
    else
      let (st', msg) := P.send n j st.honestState
      (⟨st.advice, false, st'⟩, msg)
  recv n j st msg :=
    if st.quit then st
    else ⟨st.advice, false, P.recv n j st.honestState msg⟩
  output n st := P.output n st.honestState

/-- Cleve's explicit uniform fail-stop adversary corrupting party `A` ([Cleve1986], Section 2.2,
pp. 365–366, strategies `Ã^n`, `A^n_{i0}`, `A^n_{i1}`). -/
@[expose] def cleveFaultyA (S : BitSelectionScheme) : FaultyParty :=
  cleveFaultyWith S.partyA fun n j st =>
    S.partyA.output n (localDefaultRunA S.partyA n j (S.rounds n - j) st)

/-- Cleve's explicit uniform fail-stop adversary corrupting party `B` ([Cleve1986], Section 2.2,
pp. 365–366, strategies `B^n_{i0}`, `B^n_{i1}` and initial quit). -/
@[expose] def cleveFaultyB (S : BitSelectionScheme) : FaultyParty :=
  cleveFaultyWith S.partyB fun n j st =>
    S.partyB.output n
      (localDefaultRunB S.partyB n (j + 1) (S.rounds n - (j + 1)) (S.partyB.send n j st).1)

/-! ### Uniform PPT certification of `cleveFaultyA` and `cleveFaultyB` -/

private structure LoopState (State : Type) where
  round : ℕ
  state : State

noncomputable section

private enc_structure encLoopState (State : Type) (encState : State ↪ List Bool) :
    LoopState State where
  round : encUnary, state : encState

end

attribute [local fun_prop]
  encPartySendInput_secParam_polyTime encPartySendInput_round_polyTime
  encPartySendInput_state_polyTime encPartySendInput_mk_polyTime
  encPartyRecvInput_secParam_polyTime encPartyRecvInput_round_polyTime
  encPartyRecvInput_state_polyTime encPartyRecvInput_msg_polyTime encPartyRecvInput_mk_polyTime
  encPartyOutputInput_secParam_polyTime encPartyOutputInput_state_polyTime
  encPartyOutputInput_mk_polyTime
  encAbortAdvice_isCond_polyTime encAbortAdvice_target_polyTime encAbortAdvice_trigger_polyTime
  encAbortAdvice_mk_polyTime
  encFaultyState_advice_polyTime encFaultyState_quit_polyTime encFaultyState_honestState_polyTime
  encFaultyState_mk_polyTime
  encLoopState_round_polyTime encLoopState_state_polyTime encLoopState_mk_polyTime

private def roundLoop {State : Type} (step : ℕ → ℕ → State → State) (n : ℕ) :
    ℕ → ℕ → State → State
  | _, 0, st => st
  | j, rem + 1, st => roundLoop step n (j + 1) rem (step n j st)

private def roundLoopStep {State : Type} (step : ℕ → ℕ → State → State) (n : ℕ)
    (ls : LoopState State) : LoopState State :=
  ⟨ls.round + 1, step n ls.round ls.state⟩

private theorem roundLoop_eq_iterate {State : Type} (step : ℕ → ℕ → State → State) (n : ℕ) :
    ∀ (rem j : ℕ) (st : State),
      roundLoop step n j rem st = ((roundLoopStep step n)^[rem] ⟨j, st⟩).state
  | 0, _, _ => rfl
  | rem + 1, j, st => by
    simp only [roundLoop, Function.iterate_succ_apply, roundLoopStep]
    exact roundLoop_eq_iterate step n rem (j + 1) (step n j st)

private theorem localDefaultRunA_eq_roundLoop (A : InteractiveParty) (n : ℕ) :
    ∀ (rem j : ℕ) (st : A.State),
      localDefaultRunA A n j rem st =
        roundLoop (fun n j st => A.recv n j (A.send n j st).1 []) n j rem st
  | 0, _, _ => rfl
  | rem + 1, j, _ => localDefaultRunA_eq_roundLoop A n rem (j + 1) _

private theorem localDefaultRunB_eq_roundLoop (B : InteractiveParty) (n : ℕ) :
    ∀ (rem j : ℕ) (st : B.State),
      localDefaultRunB B n j rem st =
        roundLoop (fun n j st => (B.send n j (B.recv n j st [])).1) n j rem st
  | 0, _, _ => rfl
  | rem + 1, j, _ => localDefaultRunB_eq_roundLoop B n rem (j + 1) _

private theorem iterate_roundLoopStep_bounds {State : Type} (encState : State ↪ List Bool)
    (step : ℕ → ℕ → State → State) (g : ℕ → ℕ)
    (hstep : ∀ n j st, (encState (step n j st)).length ≤ (encState st).length + 2 * g n)
    (n start : ℕ) (st : State) :
    ∀ i : ℕ,
      ((roundLoopStep step n)^[i] ⟨start, st⟩).round = start + i ∧
        (encState ((roundLoopStep step n)^[i] ⟨start, st⟩).state).length ≤
          (encState st).length + 2 * i * g n
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_roundLoopStep_bounds encState step g hstep n start st i with ⟨hr, hlen⟩
    dsimp only [roundLoopStep]
    refine ⟨by omega, ?_⟩
    have h1 := hstep n ((roundLoopStep step n)^[i] ⟨start, st⟩).round
      ((roundLoopStep step n)^[i] ⟨start, st⟩).state
    have hmul : 2 * (i + 1) * g n = 2 * i * g n + 2 * g n := by ring
    linarith

private theorem polyBounded_loop_bound {α : Type} (encIn : α ↪ List Bool)
    (secParam : α → ℕ) (hsec : ∀ x, secParam x ≤ (encIn x).length)
    {r g : ℕ → ℕ} (hr : PolynomiallyBounded r) (hg : PolynomiallyBounded g) :
    PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * (encIn x).length + 2 * r (secParam x) + 4 +
        (2 * r (secParam x) + 1) * g (secParam x)) := by
  obtain ⟨cr, dr, hrb⟩ := polynomiallyBounded_iff_le.mp hr
  obtain ⟨cg, dg, hgb⟩ := polynomiallyBounded_iff_le.mp hg
  let P : ℕ → ℕ := fun m =>
    2 * m + 2 * (cr * (m + 1) ^ dr) + 4 + (2 * (cr * (m + 1) ^ dr) + 1) * (cg * (m + 1) ^ dg)
  have hP : PolynomiallyBounded P := by
    dsimp [P]
    fun_prop
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hP
  refine PolyBounded.of_forall_le c d fun x => ?_
  have hs := hsec x
  have hr1 : r (secParam x) ≤ cr * ((encIn x).length + 1) ^ dr :=
    (hrb (secParam x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hg1 : g (secParam x) ≤ cg * ((encIn x).length + 1) ^ dg :=
    (hgb (secParam x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hmul : (2 * r (secParam x) + 1) * g (secParam x) ≤
      (2 * (cr * ((encIn x).length + 1) ^ dr) + 1) * (cg * ((encIn x).length + 1) ^ dg) :=
    Nat.mul_le_mul (by omega) hg1
  have hle : 2 * (encIn x).length + 2 * r (secParam x) + 4 +
      (2 * r (secParam x) + 1) * g (secParam x) ≤ P (encIn x).length := by
    dsimp [P]
    linarith
  exact hle.trans (hcd (encIn x).length)

private theorem computableInPolyTime_roundLoop {State : Type} (encState : State ↪ List Bool)
    (step : ℕ → ℕ → State → State) (r g : ℕ → ℕ)
    (hr : PolynomiallyBounded r) (hg : PolynomiallyBounded g)
    (hstep : ComputableInPolyTime (fun p : ℕ × LoopState State => step p.1 p.2.round p.2.state)
      (encProd encUnary (encLoopState State encState)) encState)
    (hstep_len : ∀ n j st, (encState (step n j st)).length ≤ (encState st).length + 2 * g n)
    {startFn countFn : PartySendInput State → ℕ} {initFn : PartySendInput State → State}
    (hstart : ComputableInPolyTime startFn (encPartySendInput State encState) encUnary)
    (hcount : ComputableInPolyTime countFn (encPartySendInput State encState) encUnary)
    (hinit : ComputableInPolyTime initFn (encPartySendInput State encState) encState)
    (hstart_le : ∀ x, startFn x ≤ x.round + 1)
    (hcount_le : ∀ x, countFn x ≤ r x.secParam)
    (hinit_len : ∀ x, (encState (initFn x)).length ≤ (encState x.state).length + g x.secParam) :
    ComputableInPolyTime
      (fun x : PartySendInput State => roundLoop step x.secParam (startFn x) (countFn x) (initFn x))
      (encPartySendInput State encState) encState := by
  have hpar : ComputableInPolyTime (fun x : PartySendInput State => x.secParam)
      (encPartySendInput State encState) encUnary :=
    encPartySendInput_secParam_polyTime State encState ComputableInPolyTime.id'
  have hinitL : ComputableInPolyTime
      (fun x : PartySendInput State => (⟨startFn x, initFn x⟩ : LoopState State))
      (encPartySendInput State encState) (encLoopState State encState) :=
    encLoopState_mk_polyTime State encState hstart hinit
  have hstepL : ComputableInPolyTime
      (fun p : ℕ × LoopState State => roundLoopStep step p.1 p.2)
      (encProd encUnary (encLoopState State encState)) (encLoopState State encState) := by
    have hround : ComputableInPolyTime (fun p : ℕ × LoopState State => p.2.round + 1)
        (encProd encUnary (encLoopState State encState)) encUnary := by
      have h2 := encLoopState_round_polyTime State encState
        (ComputableInPolyTime.snd encUnary (encLoopState State encState))
      realize_ppt
    exact encLoopState_mk_polyTime State encState hround hstep
  have hB := polyBounded_loop_bound (encPartySendInput State encState) PartySendInput.secParam
    (fun x => by enc_len [encPartySendInput_apply]) hr hg
  have hiter := ComputableInPolyTime.iterateWith hpar hcount hinitL hstepL hB fun x i hi => by
    rcases iterate_roundLoopStep_bounds encState step g hstep_len x.secParam (startFn x)
      (initFn x) i with ⟨hri, hleni⟩
    have hst := hstart_le x
    have hct := hcount_le x
    have hin := hinit_len x
    have hmul : 2 * i * g x.secParam + g x.secParam ≤
        (2 * r x.secParam + 1) * g x.secParam := by
      have h1 : 2 * i + 1 ≤ 2 * r x.secParam + 1 := by omega
      have h2 := Nat.mul_le_mul_right (g x.secParam) h1
      linarith
    have henc : (encLoopState State encState
        ((roundLoopStep step x.secParam)^[i] ⟨startFn x, initFn x⟩)).length =
        2 * (startFn x + i) + 1 +
          (encState ((roundLoopStep step x.secParam)^[i] ⟨startFn x, initFn x⟩).state).length := by
      rw [← hri]
      enc_len [encLoopState_apply]
    have hxin : (encPartySendInput State encState x).length =
        2 * x.secParam + 2 * x.round + 2 + (encState x.state).length := by
      enc_len [encPartySendInput_apply]
    linarith
  have hres := encLoopState_state_polyTime State encState hiter
  convert hres using 1
  funext x
  exact roundLoop_eq_iterate step x.secParam (countFn x) (startFn x) (initFn x)

private theorem length_encFaultyState_le {State : Type} (encState : State ↪ List Bool)
    (st : FaultyState State) (q : Bool) (hs : State) (k : ℕ)
    (h : (encState hs).length ≤ (encState st.honestState).length + k) :
    (encFaultyState State encState ⟨st.advice, q, hs⟩).length ≤
      (encFaultyState State encState st).length + k := by
  enc_len [encFaultyState_apply]

private theorem isPPT_cleveFaultyWith (P : InteractiveParty) (hP : P.IsPPT)
    (dec : ℕ → ℕ → P.State → Bool)
    (hdec : ComputableInPolyTime (fun x : PartySendInput P.State => dec x.secParam x.round x.state)
      (encPartySendInput P.State P.encState) encBool) :
    (cleveFaultyWith P dec).IsPPT := by
  have hinitP := hP.init_ppt
  obtain ⟨C, g, hg, hgsend, hgmsg, hgrecv⟩ := hP.state_growth
  refine ⟨?_, ?_, ?_, ?_, ⟨C, g, hg, ?_, ?_, ?_⟩⟩
  · dsimp only [cleveFaultyWith]
    realize_ppt
  · dsimp only [cleveFaultyWith]
    have hproj : ComputableInPolyTime
        (fun x : PartySendInput (FaultyState P.State) =>
          (⟨x.secParam, x.round, x.state.honestState⟩ : PartySendInput P.State))
        (encPartySendInput (FaultyState P.State) (encFaultyState P.State P.encState))
        (encPartySendInput P.State P.encState) := by
      realize_ppt
    have hdecF : ComputableInPolyTime
        (fun x : PartySendInput (FaultyState P.State) => dec x.secParam x.round x.state.honestState)
        (encPartySendInput (FaultyState P.State) (encFaultyState P.State P.encState)) encBool :=
      hdec.comp hproj
    have hsendF : ComputableInPolyTime
        (fun x : PartySendInput (FaultyState P.State) =>
          P.send x.secParam x.round x.state.honestState)
        (encPartySendInput (FaultyState P.State) (encFaultyState P.State P.encState))
        (encProd P.encState encBits) := hP.send_poly.comp hproj
    realize_ppt
  · dsimp only [cleveFaultyWith]
    have hproj : ComputableInPolyTime
        (fun x : PartyRecvInput (FaultyState P.State) =>
          (⟨x.secParam, x.round, x.state.honestState, x.msg⟩ : PartyRecvInput P.State))
        (encPartyRecvInput (FaultyState P.State) (encFaultyState P.State P.encState))
        (encPartyRecvInput P.State P.encState) := by
      realize_ppt
    have hrecvF : ComputableInPolyTime
        (fun x : PartyRecvInput (FaultyState P.State) =>
          P.recv x.secParam x.round x.state.honestState x.msg)
        (encPartyRecvInput (FaultyState P.State) (encFaultyState P.State P.encState)) P.encState :=
      hP.recv_poly.comp hproj
    realize_ppt
  · dsimp only [cleveFaultyWith]
    have hproj : ComputableInPolyTime
        (fun x : PartyOutputInput (FaultyState P.State) =>
          (⟨x.secParam, x.state.honestState⟩ : PartyOutputInput P.State))
        (encPartyOutputInput (FaultyState P.State) (encFaultyState P.State P.encState))
        (encPartyOutputInput P.State P.encState) := by
      realize_ppt
    exact hP.output_poly.comp hproj
  · intro n j st
    dsimp only [cleveFaultyWith]
    split_ifs
    · exact Nat.le_add_right _ _
    · exact length_encFaultyState_le P.encState st true st.honestState (g n) (Nat.le_add_right _ _)
    · exact length_encFaultyState_le P.encState st true _ (g n) (hgsend n j st.honestState)
    · exact length_encFaultyState_le P.encState st false _ (g n) (hgsend n j st.honestState)
  · intro n j st
    dsimp only [cleveFaultyWith]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact hgmsg n j st.honestState
    · exact hgmsg n j st.honestState
  · intro n j st msg
    dsimp only [cleveFaultyWith]
    cases hq : st.quit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := length_encFaultyState_le P.encState st false (P.recv n j st.honestState msg)
        (C * msg.length + g n) (by
          have := hgrecv n j st.honestState msg
          omega)
      omega
    · simp only [↓reduceIte]
      omega

/-- Uniform strict PPT certificate for `cleveFaultyA S`, proved directly from `S.IsPPT`. -/
theorem isPPT_cleveFaultyA (S : BitSelectionScheme) (hPPT : S.IsPPT) :
    (cleveFaultyA S).IsPPT := by
  have hrounds := hPPT.rounds_poly
  have hsend := hPPT.partyA_ppt.send_poly
  have hrecv := hPPT.partyA_ppt.recv_poly
  have hout := hPPT.partyA_ppt.output_poly
  obtain ⟨_, g, hg, hgsend, _, hgrecv⟩ := hPPT.partyA_ppt.state_growth
  have hstep : ComputableInPolyTime
      (fun p : ℕ × LoopState S.partyA.State =>
        S.partyA.recv p.1 p.2.round (S.partyA.send p.1 p.2.round p.2.state).1 [])
      (encProd encUnary (encLoopState S.partyA.State S.partyA.encState)) S.partyA.encState := by
    have hsendIn : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyA.State =>
          (⟨p.1, p.2.round, p.2.state⟩ : PartySendInput S.partyA.State))
        (encProd encUnary (encLoopState S.partyA.State S.partyA.encState))
        (encPartySendInput S.partyA.State S.partyA.encState) := by realize_ppt
    have h1 : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyA.State => (S.partyA.send p.1 p.2.round p.2.state).1)
        (encProd encUnary (encLoopState S.partyA.State S.partyA.encState)) S.partyA.encState :=
      (ComputableInPolyTime.fst S.partyA.encState encBits).comp (hsend.comp hsendIn)
    have hrecvIn : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyA.State =>
          (⟨p.1, p.2.round, (S.partyA.send p.1 p.2.round p.2.state).1, []⟩ :
            PartyRecvInput S.partyA.State))
        (encProd encUnary (encLoopState S.partyA.State S.partyA.encState))
        (encPartyRecvInput S.partyA.State S.partyA.encState) := by realize_ppt
    exact hrecv.comp hrecvIn
  have hrun : ComputableInPolyTime
      (fun x : PartySendInput S.partyA.State =>
        localDefaultRunA S.partyA x.secParam x.round (S.rounds x.secParam - x.round) x.state)
      (encPartySendInput S.partyA.State S.partyA.encState) S.partyA.encState := by
    have hloop := computableInPolyTime_roundLoop S.partyA.encState
      (fun n j st => S.partyA.recv n j (S.partyA.send n j st).1 []) S.rounds g
      hrounds.polynomiallyBounded hg hstep
      (fun n j st => by
        have h1 := hgsend n j st
        have h2 := hgrecv n j (S.partyA.send n j st).1 []
        simp only [List.length_nil, mul_zero, add_zero] at h2
        omega)
      (startFn := fun x => x.round) (countFn := fun x => S.rounds x.secParam - x.round)
      (initFn := fun x => x.state) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun _ => Nat.le_succ _) (fun _ => Nat.sub_le _ _) (fun _ => Nat.le_add_right _ _)
    convert hloop using 1
    funext x
    exact localDefaultRunA_eq_roundLoop S.partyA x.secParam _ _ _
  have houtIn : ComputableInPolyTime
      (fun x : PartySendInput S.partyA.State =>
        (⟨x.secParam,
          localDefaultRunA S.partyA x.secParam x.round (S.rounds x.secParam - x.round) x.state⟩ :
          PartyOutputInput S.partyA.State))
      (encPartySendInput S.partyA.State S.partyA.encState)
      (encPartyOutputInput S.partyA.State S.partyA.encState) := by realize_ppt
  exact isPPT_cleveFaultyWith S.partyA hPPT.partyA_ppt _ (hout.comp houtIn)

/-- Uniform strict PPT certificate for `cleveFaultyB S`, proved directly from `S.IsPPT`. -/
theorem isPPT_cleveFaultyB (S : BitSelectionScheme) (hPPT : S.IsPPT) :
    (cleveFaultyB S).IsPPT := by
  have hrounds := hPPT.rounds_poly
  have hsend := hPPT.partyB_ppt.send_poly
  have hrecv := hPPT.partyB_ppt.recv_poly
  have hout := hPPT.partyB_ppt.output_poly
  obtain ⟨_, g, hg, hgsend, _, hgrecv⟩ := hPPT.partyB_ppt.state_growth
  have hstep : ComputableInPolyTime
      (fun p : ℕ × LoopState S.partyB.State =>
        (S.partyB.send p.1 p.2.round (S.partyB.recv p.1 p.2.round p.2.state [])).1)
      (encProd encUnary (encLoopState S.partyB.State S.partyB.encState)) S.partyB.encState := by
    have hrecvIn : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyB.State =>
          (⟨p.1, p.2.round, p.2.state, []⟩ : PartyRecvInput S.partyB.State))
        (encProd encUnary (encLoopState S.partyB.State S.partyB.encState))
        (encPartyRecvInput S.partyB.State S.partyB.encState) := by realize_ppt
    have h1 : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyB.State => S.partyB.recv p.1 p.2.round p.2.state [])
        (encProd encUnary (encLoopState S.partyB.State S.partyB.encState)) S.partyB.encState :=
      hrecv.comp hrecvIn
    have hsendIn : ComputableInPolyTime
        (fun p : ℕ × LoopState S.partyB.State =>
          (⟨p.1, p.2.round, S.partyB.recv p.1 p.2.round p.2.state []⟩ :
            PartySendInput S.partyB.State))
        (encProd encUnary (encLoopState S.partyB.State S.partyB.encState))
        (encPartySendInput S.partyB.State S.partyB.encState) := by realize_ppt
    exact (ComputableInPolyTime.fst S.partyB.encState encBits).comp (hsend.comp hsendIn)
  have hinitB : ComputableInPolyTime
      (fun x : PartySendInput S.partyB.State => (S.partyB.send x.secParam x.round x.state).1)
      (encPartySendInput S.partyB.State S.partyB.encState) S.partyB.encState :=
    (ComputableInPolyTime.fst S.partyB.encState encBits).comp hsend
  have hrun : ComputableInPolyTime
      (fun x : PartySendInput S.partyB.State =>
        localDefaultRunB S.partyB x.secParam (x.round + 1) (S.rounds x.secParam - (x.round + 1))
          (S.partyB.send x.secParam x.round x.state).1)
      (encPartySendInput S.partyB.State S.partyB.encState) S.partyB.encState := by
    have hloop := computableInPolyTime_roundLoop S.partyB.encState
      (fun n j st => (S.partyB.send n j (S.partyB.recv n j st [])).1) S.rounds g
      hrounds.polynomiallyBounded hg hstep
      (fun n j st => by
        have h1 := hgrecv n j st []
        simp only [List.length_nil, mul_zero, add_zero] at h1
        have h2 := hgsend n j (S.partyB.recv n j st [])
        omega)
      (startFn := fun x => x.round + 1) (countFn := fun x => S.rounds x.secParam - (x.round + 1))
      (initFn := fun x => (S.partyB.send x.secParam x.round x.state).1)
      (by realize_ppt) (by realize_ppt) hinitB
      (fun _ => le_rfl) (fun _ => Nat.sub_le _ _) (fun x => hgsend x.secParam x.round x.state)
    convert hloop using 1
    funext x
    exact localDefaultRunB_eq_roundLoop S.partyB x.secParam _ _ _
  have houtIn : ComputableInPolyTime
      (fun x : PartySendInput S.partyB.State =>
        (⟨x.secParam,
          localDefaultRunB S.partyB x.secParam (x.round + 1)
            (S.rounds x.secParam - (x.round + 1)) (S.partyB.send x.secParam x.round x.state).1⟩ :
          PartyOutputInput S.partyB.State))
      (encPartySendInput S.partyB.State S.partyB.encState)
      (encPartyOutputInput S.partyB.State S.partyB.encState) := by realize_ppt
  exact isPPT_cleveFaultyWith S.partyB hPPT.partyB_ppt _ (hout.comp houtIn)

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
