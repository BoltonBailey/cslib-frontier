/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Classical
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Local
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Replacement
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AbsorbQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AttachQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalTester
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalCounters
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Reply
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Classical
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalClassical
import CslibFrontier.Crypto.Protocols.UC.Quantum.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Wrappers
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWrap
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Finite
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelBase
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelPair
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontierTests.Crypto.UCPPT

/-!
# A party port that lends a wire

The party port of the protocol lends one wire of the environment. The protocol is
`QProtocol.compose forwarder hadamardFunc`: the honest party of `forwarder` has no register and
keeps no quantum state; it answers its input by calling the party port of the subroutine, re-lending
the wire it was lent. The subroutine `hadamardFunc` is a functionality (no register) whose party
port lends one wire and applies a Hadamard to it.

In `partyLend_law` the environment, whose wire starts in `|0⟩`, applies a Hadamard to its wire,
calls the honest party lending the wire, and reads the wire. The functionality's Hadamard, two
hops below the environment, cancels the environment's own, so the readout is `0` with probability
one. Without the party call the readout would be uniform.

The strict-QPT examples below check a one-wire adversary and ideal functionality that echo
the request, and the zero-initialization requirement for an input-reading environment.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCQuantumPartyLend

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### The protocol -/

/-- A functionality whose party port lends one wire and applies a Hadamard to it. It has no
register, and its network port does nothing. -/
noncomputable abbrev hadamardFunc :
    QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Fin 1) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun s => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨1, Function.Embedding.inr, .unitary Gate.hadamard⟩)
            pure (some (), s)
        | .inr () => fun s => pure ((), s) }

/-- The forwarding party's ports: the device of the one wire it is lent (it has none of its own),
and the subroutine's party port, which lends one wire. -/
abbrev FwdPorts (In Out : Type) :=
  QPorts (Empty ⊕ Fin 1) (fun _ : Fin 1 × In => Fin 1) (partySpec 1 In Out)

/-- A hybrid protocol whose party port lends one wire: the party answers its input by calling the
subroutine's party port with the same input, re-lending the wire. It has no register; its network
port does nothing. -/
abbrev forwarderOn (In Out : Type) :
    QHybridProtocol 1 In Out Unit Unit In Out (fun _ => Empty)
    (fun _ _ => Fin 1) (fun _ _ => Fin 1) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => fun s => (fun r => (r, s)) <$>
            ProbOracleComp.query (spec := FwdPorts In Out) (.inr ⟨p, Function.Embedding.inr⟩)
        | .inr () => fun s => pure ((), s) }

/-- The one-wire forwarder used with the Hadamard subroutine. -/
abbrev forwarder := forwarderOn Unit Unit

/-- The protocol: the forwarder with the Hadamard functionality as its subroutine. -/
noncomputable abbrev fwdProtocol := QProtocol.compose forwarder hadamardFunc

/-- The network port of `fwdProtocol`: the forwarder's own message, and the functionality's routed
network port. -/
abbrev NetQπ := Unit ⊕ RoutedNetQ 1 Unit Unit

/-- The replies of that network port. -/
abbrev NetRπ := Unit ⊕ RoutedNetR Unit Unit

/-- What a call of that network port lends: one wire for a corrupted party's input of the
functionality, nothing otherwise. -/
abbrev LNπ : NetQπ → Type :=
  Sum.elim (fun _ => Empty) (Sum.elim (fun _ : Fin 1 × Unit => Fin 1) (fun _ => Empty))

/-- An adversary with no wires that does nothing. -/
noncomputable abbrev idleAdv : QExecAdversary 1 Unit Unit NetQπ NetRπ Unit Bool (fun _ _ => Fin 1)
    (fun _ => LNπ) (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => pure (false, s) }

/-! ### The environment -/

/-- The environment's ports: the device of its wire, the party port, whose calls lend one wire,
and the adversary, whose calls lend none. -/
abbrev EnvPorts :=
  QPorts (Fin 1) (Sum.elim (fun _ : Fin 1 × Unit => Fin 1) (fun _ : Unit => Empty))
    (execSpec 1 Unit Unit Unit Bool)

/-- The environment lends its only wire. -/
def lend : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- Apply a Hadamard to the environment's wire, call the honest party lending it, read the wire,
and output the negated readout. -/
noncomputable def lendProg : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts)
    (.inl ⟨1, Function.Embedding.refl _, .unitary Gate.hadamard⟩)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inl (0, ()), lend⟩)
  let m ← ProbOracleComp.query (spec := EnvPorts) (.inl ⟨1, Function.Embedding.refl _, .measure⟩)
  pure !(m 0)

/-- The environment: one wire in `|0⟩`, running `lendProg`. -/
noncomputable abbrev lendEnv :
    QEnvironment 1 Unit Unit Unit Bool (fun _ _ => Fin 1) (fun _ _ => Empty) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog _ _ := lendProg

/-! ### The execution -/

/-- The joint register: the environment's wire, the adversary's (none) and the protocol's (none:
the forwarder's and the functionality's). -/
abbrev Sys := Fin 1 ⊕ (Empty ⊕ (Empty ⊕ Empty))

/-- The closed system, placed below the environment. -/
noncomputable abbrev LSys (κ : ℕ) := (qExecMachine fwdProtocol idleAdv κ ∅).host (Fin 1)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qExecMachine fwdProtocol idleAdv κ ∅).State := ((), ((), ()))

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the environment's wire lies in the joint register. -/
abbrev envWire : Fin 1 ↪ Sys := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- The functionality's Hadamard, two hops below the environment, acts on the environment's wire. -/
theorem run_lend (κ : ℕ) :
    (LSys κ).runFrom lendProg (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary Gate.hadamard⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary Gate.hadamard⟩)
      let m ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (!(m 0), sysState κ)) := by
  simp only [lendProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- **A party port that lends a wire.** The honest party forwards the environment's wire to the
functionality, whose Hadamard cancels the environment's: the readout is `0` with certainty. -/
theorem partyLend_law (κ : ℕ) (z : List Bool) :
    qExec fwdProtocol idleAdv ∅ lendEnv κ z = PMF.pure true := by
  rw [qExec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_lend, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul, ← map_mul, Gate.hadamard_mul_self, map_one,
    DeviceState.evolve_one]
  simp only [measure_basis, PMF.pure_bind, PMF.pure_map]
  rfl

/-! ### Counting imported calls

A machine applies a gate to the caller's wire, draws a private coin and forwards the wire.
Only the last operation consumes its imported-call allowance.
-/

namespace ImportedCalls

private abbrev wires (_ : Unit) := Fin 1
private abbrev reply (_ : Unit) := Unit
private abbrev ports := QPorts (Empty ⊕ Fin 1) wires reply

private noncomputable def forward : QMachine Empty wires reply wires reply where
  State := Unit
  init := pure ()
  handle _ s := do
    let _ ← ProbOracleComp.query (spec := ports)
      (.inl ⟨1, Function.Embedding.inr, .unitary Gate.hadamard⟩)
    let _ ← ProbOracleComp.sample (spec := ports) (ProbComp.unifFin 1)
    let r ← ProbOracleComp.query (spec := ports) (.inr ⟨(), Function.Embedding.inr⟩)
    pure (r, s)

private theorem oneCall : ImportedBound forward 1 := by
  intro q s
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun _ => ?_⟩
  exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

example : ¬ ImportedBound forward 0 := by
  intro h
  have hgate := OracleComp.IsCostBounded.liftBind_iff.mp (h () ())
  have hcoin := OracleComp.IsCostBounded.liftBind_iff.mp (hgate.2 ())
  have hport := OracleComp.IsCostBounded.liftBind_iff.mp (hcoin.2 0)
  exact Nat.not_succ_le_zero 0 hport.1

example : ImportedBound (forward.comp forward) 1 := oneCall.comp oneCall

end ImportedCalls

/-! ### A shared wire and two private registers

Each machine samples a private index and measures both its private register and the
wire on loan. Its reply determines the next request. Both calls borrow the same wire.
-/

namespace Paired

private abbrev lend (_ : Bool) := Fin 1
private abbrev reply (_ : Bool) := Bool

private abbrev probe : QMachine.Parallel.Closed (Fin 2) lend reply where
  State := Fin 2
  init := ProbComp.unifFin 1
  handle b i := do
    let m ← ProbOracleComp.query
      (spec := QPorts (Fin 2 ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl ⟨3, (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm.toEmbedding, .measure⟩)
    pure (m i.castSucc ^^ m 2 ^^ b, if m 2 then 1 else 0)

private abbrev ports := QPorts (Fin 1) (Sum.elim lend lend) (reply ⊕ₒ reply)

private abbrev client : ProbOracleComp ports Bool := do
  let b ← ProbOracleComp.query (spec := ports) (.inr ⟨.inl true, Function.Embedding.refl _⟩)
  ProbOracleComp.query (spec := ports) (.inr ⟨.inr b, Function.Embedding.refl _⟩)

example {R : Type} [Fintype R] [DecidableEq R] (ρ : DeviceState (Wires.card (Fin 1)) R Unit) :
    let moved := probe.place (Equiv.swap 0 1)
    (QMachine.Parallel.pair moved moved).run client ρ =
      (QMachine.Parallel.pair probe probe).run client ρ :=
  QMachine.Parallel.congr (probe.place_run _) (probe.place_run _) client ρ

private theorem probe_bound : probe.IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.query _, fun _ _ => ?_⟩
  exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

example : (QMachine.Parallel.pair probe probe).IsBounded 2 :=
  QMachine.Parallel.isBounded probe_bound probe_bound

example : ¬ (QMachine.Parallel.pair probe probe).IsBounded 1 := by
  intro h
  have first := OracleComp.IsCostBounded.liftBind_iff.mp h.1
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp (first.2 0)).1

end Paired

/-! A private Hadamard followed by measurement. The second machine moves the measured
wire to the other half of the register and stores the complement of the classical bit. -/

namespace Reversed

private abbrev wires := Fin 1 ⊕ Fin 1
private abbrev ports := QPorts (wires ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty

private noncomputable abbrev read (i : Fin 1 ↪ wires) : ProbOracleComp ports Bool := do
  let _ ← ProbOracleComp.query (spec := ports)
    (.inl ⟨1, i.trans Function.Embedding.inl, .unitary Gate.hadamard⟩)
  let m ← ProbOracleComp.query (spec := ports) (.inl ⟨1, i.trans Function.Embedding.inl, .measure⟩)
  pure (m 0)

private noncomputable abbrev first :
    QMachine.Parallel.Closed wires (fun _ : Unit => Empty) (fun _ => Bool) where
  State := Bool
  init := pure false
  handle _ s := (fun b => (s && b, !s)) <$> read Function.Embedding.inl

private noncomputable abbrev second :
    QMachine.Parallel.Closed wires (fun _ : Unit => Empty) (fun _ => Bool) where
  State := Bool
  init := pure true
  handle _ s := (fun b => (!s && b, !s)) <$> read Function.Embedding.inr

example : QMachine.RunEq first second := by
  apply QMachine.runEq_of_place (Equiv.sumComm _ _) Bool.not
  · simp [first, second]
  · intro q s
    cases s <;> rfl

end Reversed

end CslibFrontierTests.Crypto.UCQuantumPartyLend

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Strict QPT at a port that lends a wire

The adversary and the ideal backdoor echo the full request, for every parameter
and every word length. Their private classical states carry no data.
-/

open CslibFrontierTests.Crypto.UCPPT

private abbrev echo : QAdversary 1 (List Bool) (List Bool) OracleSpec.empty
        (fun _ (_ : Empty) => Empty) (fun _ _ => Fin 1) :=
      { Reg := fun _ => Fin 1
        machine := fun _ _ =>
          { State := PUnit
            init := pure PUnit.unit
            handle := fun q s => pure (q, s) } }

private theorem echo_isQPT :
    echo.IsQPT WordInterface.empty msgPort (cardI := fun _ _ => 0) (fun _ q => q.elim)
      (cardA := fun _ _ => 1) (fun _ _ => Equiv.refl _) := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    own := fun _ => Fin.valEmbedding
    init := ?_
    handle := ?_
    normalize := ComputableInPolyTime.const []
    lendCard := ComputableInPolyTime.const 1
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := ?_
    elementary := fun _ _ _ _ => OracleComp.QueriesSatisfy.pure _ }⟩
  · exact (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits) []).isPPTOn
  · have h : ComputableInPolyTime
        (fun x : PPTParam 1 × (Unit × List Bool) × List Bool => (x.2.1.2, ([] : List Bool)))
        (encHandlerCall (encPPTParam 1) (encFinite Unit) encBits) (encProd encBits encBits) := by
      unfold encHandlerCall
      polytime
    exact h.isOraclePPTOn
  · intro p request s result hresult
    rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hresult
    rcases hresult with ⟨_, _, rfl⟩
    exact Nat.le_refl 0

/-! ### Forwarding a request alongside the echo adversary

The left port normalizes a request to one bit and lends `κ` wires in order. The right port
keeps the original echo handler.
-/

private abbrev pass :=
  DepWordInterface.net (Q := fun _ => Bool) (R := fun _ => List Bool) (fun _ => coinInputPort)

private abbrev passLend (κ : ℕ) (_ : Bool) : Fin κ ≃ Fin κ := Equiv.refl _

open DepWordInterface in
example :
    QMachine.IsDepQPTFamily
      (DepLift.machine echo.machine (fun _ => netSpec Bool (List Bool)) (fun κ _ => Fin κ))
      (pass.sum (DepWordInterface.const WordInterface.empty))
      (pass.sum (DepWordInterface.const (WordInterface.net msgPort)))
      (lendSum passLend (cardR := fun _ _ => 0) (fun _ q => q.elim))
      (lendSum passLend (cardR := fun _ _ => 1) (fun _ _ => Equiv.refl _)) := by
  obtain ⟨cert⟩ := echo_isQPT
  refine ⟨cert.liftRight pass passLend (.const (WordInterface.net coinInputPort)) ?_⟩
  unfold HasLendCard
  polytime

example (w : List Bool) :
    DepLift.passWord pass (fun κ _ => κ) 3 () w =
      encProd encBits (encList encUnary) ([w.headD false], [0, 1, 2]) := by
  rfl

example :
    let echo : QIdealFunctionality 1 (List Bool) (List Bool) (List Bool) (List Bool)
        (fun _ _ => Fin 1) (fun _ _ => Fin 1) :=
      { State := PUnit
        init := fun _ _ => pure PUnit.unit
        onInput := fun _ _ _ s => pure (none, s)
        onBackdoor := fun _ q s => pure (q, s) }
    echo.IsQPT (WordPort.party msgPort) msgPort
      (cardP := fun _ _ => 1) (fun _ _ => Equiv.refl _)
      (cardB := fun _ _ => 1) (fun _ _ => Equiv.refl _) := by
  intro echo
  refine ⟨{
    stateCodec := punitWordCodec
    init := ?_
    onInput := ?_
    onBackdoor := ?_
    normalize := ComputableInPolyTime.const []
    lendCard_onInput := ComputableInPolyTime.const 1
    lendCard_onBackdoor := ComputableInPolyTime.const 1
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve_onInput := fun _ _ _ _ _ => Nat.le_refl 0
    preserve_onBackdoor := fun _ _ _ _ _ => Nat.le_refl 0
    elementary_onInput := fun _ _ _ _ => OracleComp.QueriesSatisfy.pure _
    elementary_onBackdoor := fun _ _ _ => OracleComp.QueriesSatisfy.pure _ }⟩
  · exact (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 1))))
      (encOut := encBits) []).isPPTOn
  · have h := ComputableInPolyTime.const (encIn := encProd encUnary (encProd encBits encBits))
      (encOut := encProd encBits encBits) ((WordPort.party (n := 1) msgPort).reply none, [])
    exact h.isOraclePPTOn
  · have h : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (x.2.1, ([] : List Bool)))
        (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) := by polytime
    exact h.isOraclePPTOn

/-! ### Exposing the subroutine network

The same one-wire forwarder now accepts arbitrary words and sends each request to its
subroutine. Wrapping it adds a network port that lends κ wires.
-/

section Wrapper

open CslibFrontierTests.Crypto.UCQuantumPartyLend DepWordInterface

private abbrev wordForwarder := forwarderOn (List Bool) (List Bool)
private abbrev wordParty := WordPort.party (n := 1) msgPort
private abbrev noWire (_ : ℕ) (_ : Unit) : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
private abbrev oneWire (_ : ℕ) (_ : Fin 1 × List Bool) : Fin 1 ≃ Fin 1 := Equiv.refl _

private theorem forwarder_isQPT :
    wordForwarder.IsQPT wordParty unitPort wordParty oneWire noWire oneWire := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    own := fun _ => Function.Embedding.ofIsEmpty
    init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits) []).isPPTOn
    handle := ?_
    normalize := ComputableInPolyTime.const []
    lendCard := HasLendCard.sum (iL := .const (WordInterface.net wordParty))
      (iE := .const (WordInterface.net unitPort)) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0)
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := ?_
    elementary := ?_ }⟩
  · let enc := DepLift.inputEnc 1 (Unit ⊕ Unit)
    refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x : DepLift.Input 1 (Unit ⊕ Unit) => x.2.1.1)
      (branch := fun ch x => qWordHandleDep wordForwarder
        (.const (WordInterface.net wordParty)) (.const (WordInterface.protocol wordParty unitPort))
        oneWire (lendSum oneWire noWire) (fun _ => Function.Embedding.ofIsEmpty)
        (fun _ _ => punitWordCodec) x.1 (ch, x.2.1.2) x.2.2)
      (by unfold enc DepLift.inputEnc encHandlerCall; polytime) ?_
    rintro (u | u)
    · have hq := IsOraclePPTOn.query_take (.inr () : DeviceOperation ⊕ Unit)
        (DepLift.passWord_ppt (n := 1) (cardL := fun _ _ => 1) (Unit ⊕ Unit)
          (UniformNormalization.const (WordInterface.net wordParty))
          (ComputableInPolyTime.const 1) ())
        (limit := fun x => x.1.replyBound)
        (by unfold DepLift.inputEnc encHandlerCall; polytime)
      have hr := ((WordInterface.net wordParty).computable_replyNormalize.comp
        ((ComputableInPolyTime.const (encIn := encBits) (encOut := encFinite Unit) ()).prod
          ComputableInPolyTime.id')).prod (ComputableInPolyTime.const (encOut := encBits) [])
      refine (hq.map hr).congr fun x _ oracle s =>
        congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
      rfl
    · exact (ComputableInPolyTime.const (encIn := enc) (encOut := encProd encBits encBits)
        (unitPort.reply (), ([] : List Bool))).isOraclePPTOn
  · intro p request s result hresult
    rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hresult
    obtain ⟨_, _, rfl⟩ := hresult
    exact Nat.le_refl 0
  · rintro κ C (q | ⟨⟩) s
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩
    · exact OracleComp.QueriesSatisfy.pure _

example :
    QMachine.IsQPTFamily
      (fun κ C => (wordForwarder κ C).hybridWrap
        (LNQ := fun _ => Fin κ) (NQ := List Bool) (NR := List Bool))
      (WordInterface.protocol wordParty msgPort)
      (WordInterface.protocol wordParty (WordPort.sum unitPort msgPort))
      (lendSum oneWire (fun _ _ => Equiv.refl _))
      (lendSum oneWire (lendSum noWire (fun _ _ => Equiv.refl _))) := by
  apply forwarder_isQPT.hybridWrap
  polytime

end Wrapper

/-! The same program reads its first input bit with either initial state.
Only the zero-initialized version meets the uniform certificate. -/

example (b : Bool) :
    let reader : QEnvironmentOn (fun _ (_ : Empty) => Empty) OracleSpec.empty :=
      { Reg := fun _ => Fin 1
        init := fun _ _ => basis fun _ => b
        prog := fun _ z => pure (z.headD false) }
    reader.IsQPT WordInterface.empty (cardS := fun _ _ => 0) (fun _ q => q.elim) ↔ b = false := by
  intro reader
  constructor
  · rintro ⟨_, _, _, h⟩
    cases b with
    | false => rfl
    | true =>
      have he : basis (fun _ : Fin 1 => true) = basis (fun _ => false) := h 0 []
      let z : (Fin 1 → Bool) × Unit := (fun _ => false, ())
      have hz := congrArg (fun s => s.density z z) he
      simp [basis, pureState_apply, ket_apply, z, funext_iff] at hz
  · rintro rfl
    refine ⟨fun _ => Fin.valEmbedding, ?_, fun _ _ => OracleComp.QueriesSatisfy.pure _,
      fun _ _ => rfl⟩
    have h : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
      polytime
    exact h.isOraclePPTOn

/-! ### Admission of a forwarding adversary and an input-reading tester

There is one party. The adversary forwards each control request to the routed network and
returns the answer. The tester reads the first auxiliary bit, defaulting to false.
-/

namespace Computational

private abbrev bitPort : WordPort Bool Bool where
  query := encBool
  queryDecoder := Decoder.bool
  reply := encBool
  replyDecoder := Decoder.bool

private abbrev partyBit := WordPort.party (n := 1) bitPort
private abbrev routedBit := WordPort.sum partyBit bitPort
private abbrev wire (_ : ℕ) (_ : Bool) := Empty
private abbrev routeWire (_ : ℕ) :=
  Sum.elim (fun _ : Fin 1 × Bool => Empty) (fun _ : Bool => Empty)
private abbrev order (k : ℕ) (q) : routeWire k q ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
private abbrev boundaryBit := Boundary.const partyBit routedBit noLend order
private abbrev networkBit := Network.const wire Bool
private abbrev w : RoutedPort boundaryBit networkBit :=
  ⟨.const (.net routedBit), fun _ _ => 0, order⟩

private abbrev attacker : Adversary boundaryBit networkBit :=
  fun _ => { Reg := fun _ => Empty
             machine := fun k _ => QMachine.ofMachine (routeWire k) (routeWire k) (Machine.id _) }

private theorem attacker_eligible_for {card : ℕ → RoutedNetQ 1 Bool Bool → ℕ}
    (lend : ∀ k q, routeWire k q ≃ Fin (card k q)) :
    (Profile.bounded (B := boundaryBit) (N := networkBit)
      ⟨.const (.net routedBit), card, lend⟩).Eligible attacker := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x => (routedBit.reply x).length)).bddAbove
  have hp := (Machine.isPPTFamily_id (n := 1) (.net routedBit)).toQ
    lend order (ComputableInPolyTime.const 0)
  refine ⟨hp, ⟨fun _ => r, PolyBounded.const r, ?_⟩, 1, ?_⟩
  · intro p q pos s x _
    exact hr (Set.mem_range_self x.1)
  · intro k C
    rw [Polynomial.eval_one]
    exact (QMachine.isBounded_ofMachine (LI := routeWire k) (LE := routeWire k)
      (Machine.id _) 1).mpr
      (Machine.isBounded_id _)

private theorem attacker_eligible : (Profile.bounded w).Eligible attacker :=
  attacker_eligible_for order

private noncomputable abbrev inputReader {n : ℕ} (B : Boundary n) : Tester B :=
  fun _ => { Reg := fun _ => Empty
             init := fun _ _ => basis fun _ => false
             prog := fun _ z => pure (z.headD false) }

private theorem inputReader_admitted {n : ℕ} {B : Boundary n} {N : Network}
    (port : RoutedPort B N) (A : Adversary B N) (C : Corruptions n) :
    (Profile.bounded port).Tests A C (inputReader B) := by
  refine ⟨⟨fun _ => Function.Embedding.ofIsEmpty, ?_,
    fun _ _ => OracleComp.QueriesSatisfy.pure _, fun _ _ => rfl⟩,
    fun _ _ => ⟨0, fun _ => .pure _ _⟩⟩
  have h : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    polytime
  exact h.isOraclePPTOn

private noncomputable abbrev reader := inputReader boundaryBit

private theorem reader_admitted (C : Corruptions 1) :
    (Profile.bounded w).Tests attacker C reader :=
  inputReader_admitted w attacker C

example (C : Corruptions 1) :
    (Profile.importBounded w).Eligible attacker ∧
    (Profile.importBounded w).Tests attacker C reader ∧
    (Profile.all w).Eligible attacker ∧ (Profile.all w).Tests attacker C reader :=
  ⟨attacker_eligible.importBounded, reader_admitted C, ⟨attacker_eligible.1, trivial⟩,
    ⟨(reader_admitted C).1, trivial⟩⟩

example (k : ℕ) : reader k k [true] ≠ reader k k [false] := by
  intro h
  cases h

private abbrev requireCorrupt := (Profile.bounded w).andTester (fun _ D _ => 0 ∈ D)

example :
    requireCorrupt.Tests attacker {0} reader ∧ ¬ requireCorrupt.Tests attacker ∅ reader := by
  simp only [requireCorrupt, Profile.tests_andTester_iff, reader_admitted, true_and]
  simp

/-! ### A closed strict-QPT execution

The two-party coin store can grow its state and return arbitrarily long replies. This
tester reads its first auxiliary bit and needs no reply space on either link.
-/

private abbrev ctrl := WordPort.sum coinPartyPort unitPort
private abbrev routed := RoutedPort.const coinPartyPort ctrl noLend noLend unitPort noLend
private noncomputable abbrev storeFamily :=
  Family.ofProtocol coinPartyPort ctrl coinStore.toProtocol
private abbrev dummy : ExecAdversary 2 Bool (List Bool) Unit Unit
    (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit) :=
  Cslib.Crypto.Protocols.UC.dummyAdversary 2 _ _
private abbrev auxReader : Environment 2 Bool (List Bool)
    (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit) :=
  fun _ z => pure (z.headD false)

example (C : Corruptions 2) :
    let A := fun _ : ℕ => dummy.toQ (LAdv := fun _ _ => Empty)
    let Z := fun _ : ℕ => auxReader.toQ
    let p := Profile.execCut routed storeFamily
    p.Eligible A ∧ p.Tests A C Z ∧ (Profile.all routed).withAdversaryCap.Tests A C Z ∧
      Quantum.IsQPT encBool (run storeFamily A C Z) := by
  intro A Z p
  have hp := coinStore_toProtocol_isPPT.toQ noLend noLend
    (HasLendCard.sum (iL := .const (.net coinPartyPort)) (iE := .const (.net unitPort))
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0))
  have hF : storeFamily.IsRoutedQPT routed :=
    Family.isRoutedQPT_const hp (WordPort.computable_partyIndex coinInputPort)
  have hA : (Profile.all routed).Eligible A :=
    Profile.eligible_all_toQ coinPartyPort ctrl unitPort (Adversary.isPPT_dummyAdversary 2 ctrl)
  have hZ : (Profile.all routed).Tests A C Z := by
    apply Profile.tests_all_toQ
    have h : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
      polytime
    exact h.isOraclePPTOn
  have cap : ExecCap routed storeFamily A C Z := by
    constructor
    all_goals
      refine ⟨fun _ => 0, ComputableInPolyTime.const 0, ?_⟩
      intro e pos State oracle s s₀ _
      exact .pure _ _ _
  exact ⟨(Profile.eligible_execCut_iff _ _ _).mpr hA.1,
    (Profile.tests_execCut_iff _ _ _ _ _).mpr ⟨hZ.1, cap⟩,
    (Profile.tests_withAdversaryCap_iff _ _ _ _).mpr ⟨hZ, cap.1⟩,
    Computational.isQPT_run_of_reachable (.const _) hF hA.1 hZ.1 cap⟩

/-! ### A closed execution with a device measurement

The tester asks the forwarding adversary to call the network or the routed party,
depending on the first input bit. The network measures the protocol's private qubit.
The routed party returns a bit only if it is corrupted. We check that the input changes
the program, then certify the law after reassociation.
-/

open DepWordInterface

private abbrev bitResponder (_ : Corruptions 1) :
    QMachine (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (fun _ => Empty) (fun _ => Empty)) (protocolSpec 1 Bool Bool Bool Bool) where
  State := Unit
  init := pure ()
  handle
    | .inl (_, b) => fun s => pure (some b, s)
    | .inr b => fun s => (fun x : Fin 1 → Bool => (x 0 ^^ b, s)) <$>
        ProbOracleComp.query
          (spec := QPorts (Fin 1 ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl ⟨1, Function.Embedding.inl, .measure⟩)

private abbrev bitProtocol :
    QProtocol 1 Bool Bool Bool Bool (fun _ => Fin 1) (fun _ _ => Empty) wire :=
  fun _ => bitResponder

private theorem bitProtocol_isQPT :
    bitProtocol.IsQPT partyBit bitPort noLend noLend := by
  let _ : ∀ i, Finite (OracleSpec.empty i) := fun i => i.elim
  let _ : ∀ C, Finite (bitResponder C).State := fun _ => inferInstanceAs (Finite Unit)
  refine ⟨fixedFiniteQPTCertificate bitResponder WordInterface.empty
    (WordInterface.protocol partyBit bitPort) (cardI := fun _ => 0)
    (fun i => i.elim) (lendSum noLend noLend 0) Fin.valEmbedding ?_ ?_ ?_⟩
  · intro C
    exact OracleComp.QueriesSatisfy.pure _
  all_goals
    rintro C (⟨_, b⟩ | b) s
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩

open CslibFrontierTests.Crypto.UCQuantumPartyLend.Paired in
private theorem placedProbe_isQPT (e : ℕ → Equiv.Perm (Fin 2)) :
    QMachine.IsQPTFamily (n := 1) (fun k _ => probe.place (e k)) WordInterface.empty
      (.net bitPort) (cardI := fun _ _ => 0) (fun _ i => i.elim)
      (cardE := fun _ _ => 1) (fun _ _ => Equiv.refl _) := by
  let _ : ∀ i, Finite (OracleSpec.empty i) := fun i => i.elim
  let _ : Finite probe.State := inferInstanceAs (Finite (Fin 2))
  apply QMachine.IsQPTFamily.place (M := fun _ _ => probe) e
  refine ⟨fixedFiniteQPTCertificate (fun _ => probe) WordInterface.empty
    (.net bitPort) (cardI := fun _ => 0) (fun i => i.elim) (fun _ => Equiv.refl _)
    Fin.valEmbedding ?_ ?_ ?_⟩
  · intro C
    exact OracleComp.QueriesSatisfy.query (q := 1) ⟨1, rfl⟩
  all_goals
    intro C q s
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩

/-! ### Parallel pairing and forwarding

The left request forwards a bit while lending κ wires. The right request starts either the
one-wire echo service or the relabeled probe. The probe measures its private wires and the
wire on loan, then updates its state.
-/

open CslibFrontierTests.Crypto.UCQuantumPartyLend.Paired in
example (e : ℕ → Equiv.Perm (Fin 2)) :
    let msgs := DepWordInterface.const (WordInterface.net msgPort)
    let bits := DepWordInterface.const (WordInterface.net bitPort)
    QMachine.IsDepQPTFamily (fun κ C =>
      QMachine.Parallel.keepRight (QMachine.Parallel.pair (echo.machine κ C) (probe.place (e κ)))
        (fun _ => Fin κ) (netSpec Bool (List Bool)))
      pass (pass.sum (msgs.sum bits)) passLend
      (lendSum passLend (lendSum (cardL := fun _ _ => 1) (fun _ _ => Equiv.refl _)
        (cardR := fun _ _ => 1) (fun _ _ => Equiv.refl _))) := by
  intro msgs bits
  have h := QMachine.IsDepQPTFamily.parallelPair
    (iA := msgs) (iB := bits) echo_isQPT (placedProbe_isQPT e)
  refine QMachine.IsDepQPTFamily.keepRight h (.const (WordInterface.net coinInputPort)) ?_
  unfold HasLendCard
  polytime

private abbrev routeRequest (b : Bool) : RoutedNetQ 1 Bool Bool :=
  if b then .inl (0, b) else .inr b

private abbrev readAnswer : RoutedNetR Bool Bool → Bool :=
  Sum.elim (fun r => r.getD false) id

example (k : ℕ) :
    (((bitProtocol k ∅).routeCorrupt ∅).handle (.inr (routeRequest true))).run () =
      pure (.inl none, ()) := by
  rfl

example (k : ℕ) :
    (((bitProtocol k {0}).routeCorrupt {0}).handle (.inr (routeRequest true))).run () =
      pure (.inl (some true), ()) := by
  rfl

-- Both testers send a routed bit on their control channel and decode the capped reply.
private theorem queryBit_ppt {Ch : Type} [Finite Ch] [DecidableEq Ch] (control : Ch)
    (request : Bool → RoutedNetQ 1 Bool Bool) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Ch) encEnvParam encBool (fun e =>
      (readAnswer ∘ routedBit.replyDecoder.decode) <$> (List.take e.replyBound <$>
        ProbOracleComp.query (.inr control, encProd encBits (encList encUnary)
          (routedBit.query (request (e.aux.headD false)), [])))) := by
  have hq := IsOraclePPTOn.query_take (.inr control : DeviceOperation ⊕ Ch)
    ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b => encProd encBits (encList encUnary) (routedBit.query (request b), []))).comp
        (g := fun e : EnvParam => e.aux.headD false) (by polytime))
    (limit := EnvParam.replyBound) (by polytime)
  exact hq.map ((ComputableInPolyTime.of_finite (encIn := routedBit.reply) (encOut := encBool)
    readAnswer).comp routedBit.replyDecoder.computableInPolyTime)

private noncomputable abbrev askNetwork :
    QEnvironment 1 Bool Bool (RoutedNetQ 1 Bool Bool) (RoutedNetR Bool Bool)
      (fun _ _ => Empty) routeWire where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog k z := readAnswer <$>
    ProbOracleComp.query (spec := QPorts Empty (Sum.elim (fun _ => Empty) (routeWire k))
      (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Bool) (RoutedNetR Bool Bool)))
      (.inr ⟨.inr (routeRequest (z.headD false)), Function.Embedding.ofIsEmpty⟩)

example (k : ℕ) : askNetwork k [true] ≠ askNetwork k [false] := by
  intro h
  cases h

example (C : Corruptions 1) :
    let Z := qAbsorbAdversary C (attacker 0) askNetwork
    Quantum.IsQPT encBool (fun k z =>
      ((bitProtocol k C).routeCorrupt C).run (Z k z) (Z.init k z)) := by
  simp only [← qExec_eq_run_qAbsorbAdversary]
  have hZ : askNetwork.IsQPT (WordInterface.exec partyBit routedBit)
      (lendSum noLend order) := by
    refine ⟨fun _ => Function.Embedding.ofIsEmpty, ?_, ?_, fun _ _ => rfl⟩
    · exact queryBit_ppt (.inr () : Unit ⊕ Unit) routeRequest
    · intro k z
      exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩
  have hA := attacker_eligible_for (lendSum noLend noLend)
  refine isQPT_exec (A := attacker 0) (adv := routedBit) (lendA := order)
    (WordPort.computable_partyIndex bitPort) bitProtocol_isQPT ?_
    hA.1 hA.2.1 hZ C
  refine ⟨fun _ => 2, PolyBounded.const 2, ?_⟩
  rintro p (q | q) pos s ⟨r, s'⟩ _
  · change Option Bool at r
    cases r
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  · exact Nat.le_succ 1

/-! ### Authenticated setup and full-register advice

The adversary uses its own origin to forward a bit to the setup. The tester calls that
adversary with the first bit of its auxiliary word and has one initial advice qubit.
-/

noncomputable section
namespace AuthenticatedBit

open Cslib.Crypto.Protocols.UC.GlobalPort
open scoped Cslib.OracleSpec

private abbrev deployment : Global.Deployment 1 where
  position _ := Unit
  held _ := Set.univ
  owner _ _ := some 0
  query _ := Bool
  reply _ _ := Bool
  lend _ _ _ := Empty
  port :=
    let _ : Finite (Caller Unit) := Finite.of_injective
      (fun c => match c with
        | Caller.environment => (none : Option Bool)
        | .adversary => some true
        | .component _ => some false)
      (by rintro (_ | _ | ⟨⟩) (_ | _ | ⟨⟩) h <;> cases h <;> rfl)
    let _ : Nonempty (Caller Unit) := ⟨.adversary⟩
    ⟨.const (.net (WordPort.ofDecoder (Decoder.finite (Caller Unit × Bool)) Decoder.bool)),
      fun _ _ => 0, noLend⟩

private abbrev profile : Global.Profile deployment boundaryBit networkBit :=
  Global.Profile.all w

private abbrev forwarder : Global.Adversary deployment boundaryBit networkBit := fun _ => {
  Reg _ := Empty
  machine k C := {
    State := Unit
    init := pure ()
    handle q s :=
      let P := access (deployment.held k) (deployment.owner k) C
      let b := Sum.elim Prod.snd id q
      (fun r => (Sum.inr r, s)) <$> ProbOracleComp.query
        (spec := QPorts (Empty ⊕ routeWire k q)
          (Sum.elim (routeWire k) (Inside P (deployment.lend k k)))
          (netSpec (RoutedNetQ 1 Bool Bool) (RoutedNetR Bool Bool) ⊕ₒ
            Inside P (deployment.reply k)))
        (.inr ⟨.inr (⟨.adversary, trivial⟩, b), Function.Embedding.ofIsEmpty⟩) } }

private theorem forwarder_eligible : profile.Eligible forwarder := by
  let M := Quantum.GlobalPort.routeAccess (forwarder 0)
  let I := netSpec (RoutedNetQ 1 Bool Bool) (RoutedNetR Bool Bool) ⊕ₒ
    Stamped Unit (fun _ : Bool => Bool)
  let _ : ∀ i, Finite (I i)
    | .inl _ => inferInstanceAs (Finite (RoutedNetR Bool Bool))
    | .inr _ => inferInstanceAs (Finite Bool)
  let _ : ∀ C, Finite (M 0 C).State := fun _ => inferInstanceAs (Finite Unit)
  refine ⟨⟨fixedFiniteQPTCertificate (I := I) (M 0)
    ((w.words.sum deployment.port.words).atParam 0) (.net routedBit)
    (lendSum w.lend deployment.port.lend 0) (order 0)
    (Function.Embedding.ofIsEmpty : Empty ↪ ℕ) ?_ ?_ ?_⟩,
    trivial⟩
  · intro C
    exact OracleComp.QueriesSatisfy.pure _
  all_goals
    intro C q s
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩

private abbrev reader (C : Corruptions 1) : Global.Tester deployment boundaryBit C :=
  fun _ => {
    Reg _ := Fin 1
    init _ z := basis fun _ => z.headD false
    prog k z :=
      let P := outside (deployment.held k) (deployment.owner k) C
      readAnswer <$> ProbOracleComp.query
        (spec := QPorts (Fin 1)
          (Sum.elim (Sum.elim (fun _ => Empty) (routeWire k)) (Inside P (deployment.lend k k)))
          (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Bool) (RoutedNetR Bool Bool) ⊕ₒ
            Inside P (deployment.reply k)))
        (.inr ⟨.inl (.inr (.inr (z.headD false))), Function.Embedding.ofIsEmpty⟩) }

private theorem reader_fullTests (C : Corruptions 1) :
    profile.FullTests forwarder C (reader C) := by
  refine ⟨⟨fun _ => Fin.valEmbedding, ?_, ?_, fun _ => 1, .const 1, fun _ v => v.isLt⟩, trivial⟩
  · exact queryBit_ppt (.inl (.inr ()) : (Unit ⊕ Unit) ⊕ Unit) Sum.inr
  · intro k z
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩

private theorem reader_tests (C : Corruptions 1) :
    profile.Tests forwarder C (reader C) :=
  (reader_fullTests C).tests

private abbrev setup : Global.Setup deployment := fun _ _ => {
  State := Unit
  init := pure ()
  handle q s := pure (q.2, s) }

private abbrev family : Global.Family deployment boundaryBit networkBit where
  reg _ _ := Empty
  protocol _ _ _ := {
    State := Unit
    init := pure ()
    handle
      | .inl (_, b) => fun s => pure (some b, s)
      | .inr b => fun s => pure (b, s) }

private theorem control_width :
    ∃ b : Polynomial ℕ, ∀ k q r, (w.words.reply k q r).length ≤ b.eval k := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x => (routedBit.reply x).length)).bddAbove
  refine ⟨Polynomial.C r, fun _ _ x => ?_⟩
  rw [Polynomial.eval_C]
  exact hr (Set.mem_range_self x)

private theorem forwarder_replies :
    QMachine.IsDepReplyBounded (Global.Adversary.routed forwarder)
      (w.words.sum deployment.port.words) boundaryBit.control.words
      (lendSum w.lend deployment.port.lend) := by
  obtain ⟨b, hb⟩ := control_width
  exact .of_length b hb

-- Use the dummy itself as the core. Its unit state never changes. The witness
-- compares identical executions, then dummy closure admits every adversary.
private theorem self_emulation : Global.EmulatesOn setup profile profile family family := by
  let D : Global.Adversary deployment (dummyBoundary w) networkBit := Global.dummyAdversary w
  obtain ⟨cert, hzero⟩ := Global.exists_dummyCertificate (d := deployment) w
    (.const (.net routedBit)) (ComputableInPolyTime.const 0)
  obtain ⟨b, hb⟩ := control_width
  refine Global.EmulatesOn.of_dummy_widths (D := D) ?_ (.const (.net partyBit)) (.const (.net _))
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) cert (fun _ => 0)
    (PolyBounded.const 0) (fun p s => (hzero p.secParam p.corrupted s).le) b b hb hb
  refine ⟨⟨⟨cert⟩, trivial⟩, fun _ _ hz => hz, ?_⟩
  intro C Z _ z _
  simp only [D, Game.advantage_self]
  exact negligible_zero

example (C : Corruptions 1) :
    ∃ S, Global.Witness setup profile profile family family forwarder S ∧
      profile.Tests S C (reader C) := by
  obtain ⟨S, h⟩ := self_emulation forwarder forwarder_eligible
  exact ⟨S, h, h.carry C _ (reader_tests C)⟩

-- The absorbed tester now uses the dummy control interface.
example (C : Corruptions 1) :
    (Global.Profile.all (B := dummyBoundary w) w).Tests (Global.dummyAdversary w) C
      (Global.absorbAdversary w C forwarder (reader C)) :=
  (reader_tests C).absorb forwarder_eligible (.const (.net partyBit)) (.const (.net _))
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) forwarder_replies

-- The forwarder returns the setup's reply to the supplied bit. Its unit state
-- never changes, so the threshold is zero regardless of that state's encoding.
example : profile.Eligible (Global.compSim (w := w) forwarder forwarder) := by
  obtain ⟨cert⟩ := forwarder_eligible.1
  exact forwarder_eligible.attach (.const (.net _)) (ComputableInPolyTime.const 0)
    cert (fun _ => 0) (PolyBounded.const 0) (fun _ _ _ _ _ _ => le_max_right _ _) forwarder_replies

-- The setup forwarder meets the child threshold at zero. The original
-- input-dependent one-qubit tester still witnesses admission.
example (C : Corruptions 1) :
    ∃ S, Global.Witness setup (LiveQPT.childProfile deployment w)
      (LiveQPT.childProfile deployment w) family family forwarder S ∧
      (LiveQPT.childProfile deployment w).Tests S C (reader C) := by
  obtain ⟨cert⟩ := forwarder_eligible.1
  have he : (LiveQPT.childProfile deployment w).Eligible forwarder :=
    ⟨⟨cert⟩, forwarder_replies, cert, fun _ => 0, PolyBounded.const 0,
      fun _ _ _ _ _ _ => le_max_right _ _⟩
  refine ⟨forwarder, ⟨he, fun _ _ h => h, ?_⟩, reader_tests C⟩
  intro _ _ _ _ _
  simp only [Game.advantage_self]
  exact negligible_zero

end AuthenticatedBit

/-! ### Variable-length `List Bool` outputs in `LiveQPT.CallerFamily.compose`

Positive end-to-end witness with `Out := List Bool` outputting a `k`-bit string at security
parameter `k`, paired with a pigeonhole negative witness confirming `List Bool` admits no
constant type-wide `WordPort` reply bound.
-/

namespace VariableLengthCompose

open Cslib.Crypto.Protocols.UC.GlobalPort DepWordInterface
open scoped Cslib.OracleSpec

private theorem no_const_bound_listBool {f : List Bool → List Bool} (hf : Function.Injective f)
    (bound : ℕ) : ¬ ∀ bs, (f bs).length ≤ bound := by
  intro hb
  let g : (Fin (bound + 1) → Bool) → Σ m : Fin (bound + 1), Fin m → Bool := fun v =>
    ⟨⟨(f (List.ofFn v)).length, Nat.lt_succ_of_le (hb _)⟩, fun i => (f (List.ofFn v)).get i⟩
  have hg : Function.Injective g := fun _ _ heq => by
    have h := congrArg (fun x : Σ m : Fin (bound + 1), Fin m → Bool => List.ofFn x.2) heq
    simp only [g, List.ofFn_get] at h
    exact List.ofFn_injective (hf h)
  have hle := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_pi, Fintype.card_sigma, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hle
  rw [Nat.sum_fin_two_pow] at hle
  have h1 : 1 ≤ 2 ^ (bound + 1) := Nat.one_le_two_pow
  omega

-- Negative witness: no `WordPort` carrying `List Bool` replies admits a constant type-wide
-- reply-length bound (and hence no `FixedPort.sum` containing `Option (List Bool)` does either).
example {Q : Type} (port : WordPort Q (List Bool)) (bound : ℕ) :
    ¬ ∀ r, (port.reply r).length ≤ bound :=
  no_const_bound_listBool port.reply.injective bound

example {In SubIn NQ NR SubOut Q R : Type}
    (x : LiveQPT.FixedPort (Fin 1 × In) (Option (List Bool))) (m : LiveQPT.FixedPort NQ NR)
    (y : LiveQPT.FixedPort (Fin 1 × SubIn) (Option SubOut)) (a : LiveQPT.FixedPort Q R)
    (bound : ℕ) :
    ¬ ∀ r, ((x.sum (m.sum (y.sum a))).word.reply r).length ≤ bound := fun hb =>
  no_const_bound_listBool
    (fun _ _ h => Option.some.inj (Sum.inl.inj ((x.sum (m.sum (y.sum a))).word.reply.injective h)))
    bound (fun bs => hb (.inl (some bs)))

private abbrev dep : Global.Deployment 1 where
  position _ := Bool
  held _ := {false}
  owner _ _ := none
  query _ := Unit
  reply _ _ := Unit
  lend _ _ _ := Empty
  port :=
    let _ : Finite (Caller Bool) := Finite.of_injective
      (fun c => match c with
        | Caller.environment => (none : Option (Option Bool))
        | .adversary => some none
        | .component b => some (some b))
      (by rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl)
    let _ : Nonempty (Caller Bool) := ⟨.adversary⟩
    ⟨.const (.net (WordPort.ofDecoder (Decoder.finite (Caller Bool × Unit))
      (WordPort.replyDecoder unitPort))), fun _ _ => 0, noLend⟩

private abbrev callerPos : ∀ _ : ℕ, Set (dep.position 0) := fun _ => {true}

private abbrev xPort : LiveQPT.FixedPort (Fin 1 × List Bool) (Option (List Bool)) :=
  ⟨WordPort.party (n := 1) msgPort, fun _ _ => Empty, fun _ _ => 0, noLend⟩

private abbrev yPort : LiveQPT.FixedPort (Fin 1 × Unit) (Option Unit) :=
  ⟨WordPort.party (n := 1) unitPort, fun _ _ => Empty, fun _ _ => 0, noLend⟩

private abbrev uPort : LiveQPT.FixedPort Unit Unit :=
  ⟨unitPort, fun _ _ => Empty, fun _ _ => 0, noLend⟩

private abbrev uNet : Network := Network.const (fun _ (_ : Unit) => Empty) Unit

private abbrev uPres : Presentation (fun k => uNet.lend k k)
    (fun k => netSpec (uNet.query k) (uNet.reply k)) :=
  ⟨.const (.net unitPort), fun _ _ => 0, noLend⟩

/-- Caller family with `Out := List Bool` outputting the `k`-bit string `List.replicate k true`
on every party activation at security parameter `k`. -/
private abbrev kBitCaller : LiveQPT.CallerFamily dep callerPos xPort yPort uPort where
  reg _ _ := Empty
  prog _ j _ := {
    State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some (List.replicate j true), s)
      | .inr () => fun s => pure ((), s) }

private abbrev unitSetup : Global.Setup dep := fun _ _ => {
  State := Unit
  init := pure ()
  handle _ s := pure ((), s) }

private abbrev unitChild : Global.Family dep (yPort.boundary uPort)
    (Network.const uPort.wires Unit) where
  reg _ _ := Empty
  protocol _ _ _ := {
    State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr () => fun s => pure ((), s) }

private theorem kBitCaller_isQPT :
    QMachine.IsDepQPTFamily (LE := fun k => Sum.elim (xPort.wires k) (uPort.wires k))
      kBitCaller.stamped
      ((DepWordInterface.const (WordInterface.net yPort.word)).sum dep.port.words)
      (.const (WordInterface.protocol xPort.word uPort.word))
      (lendSum yPort.lend dep.port.lend) (lendSum xPort.lend uPort.lend) := by
  let enc := DepLift.inputEnc 1 (Unit ⊕ Unit)
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    own := fun _ => Function.Embedding.ofIsEmpty
    init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits) []).isPPTOn
    handle := ?_
    normalize := ComputableInPolyTime.const []
    lendCard := HasLendCard.sum (iL := .const (.net xPort.word)) (iE := .const (.net uPort.word))
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ h => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact Nat.le_refl 0
    elementary := fun _ _ q _ => by
      rcases q with _ | ⟨⟩ <;> exact OracleComp.QueriesSatisfy.pure _ }⟩
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun x : DepLift.Input 1 (Unit ⊕ Unit) => x.2.1.1)
    (branch := fun ch x => qWordHandleDep kBitCaller.stamped
      ((DepWordInterface.const (WordInterface.net yPort.word)).sum dep.port.words)
      (.const (WordInterface.protocol xPort.word uPort.word))
      (lendSum yPort.lend dep.port.lend) (lendSum xPort.lend uPort.lend)
      (fun _ => Function.Embedding.ofIsEmpty) (fun _ _ => punitWordCodec)
      x.1 (ch, x.2.1.2) x.2.2)
    (by unfold enc DepLift.inputEnc encHandlerCall; polytime) ?_
  rintro (⟨⟩ | ⟨⟩)
  · have hsec : ComputableInPolyTime (fun x : DepLift.Input 1 (Unit ⊕ Unit) => x.1.secParam)
        enc encUnary := by
      unfold enc DepLift.inputEnc encHandlerCall
      polytime
    have hbits : ComputableInPolyTime (fun k : ℕ => List.replicate k true) encUnary encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hout : ComputableInPolyTime
        (fun x : DepLift.Input 1 (Unit ⊕ Unit) => (true :: List.replicate x.1.secParam true, []))
        enc (encProd encBits encBits) := by
      have h1 := hbits.comp hsec
      polytime
    exact hout.isOraclePPTOn
  · exact (ComputableInPolyTime.const (encIn := enc) (encOut := encProd encBits encBits)
      ([], [])).isOraclePPTOn

private theorem kBitCaller_replyBounded :
    QMachine.IsDepReplyBounded (L := fun k => Sum.elim (xPort.wires k) (uPort.wires k))
      kBitCaller.stamped
      ((DepWordInterface.const (WordInterface.net yPort.word)).sum dep.port.words)
      (.const (WordInterface.protocol xPort.word uPort.word))
      (lendSum yPort.lend dep.port.lend) := by
  have hpoly : PolyBounded (fun p => (encPPTParam 1 p).length) (fun p => p.secParam + 1) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime (fun p : PPTParam 1 => p.secParam + 1)
        (encPPTParam 1) encUnary by polytime).polyBounded_length
  refine ⟨fun p => p.secParam + 1, hpoly, fun p q pos s out hout => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨⟩
  · have heq : out = (some (List.replicate p.secParam true), s) :=
      OracleComp.eq_of_mem_supportWith_pure hout
    subst heq
    simp [xPort, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordPort.party, msgPort]
  · have heq : out = ((), s) := OracleComp.eq_of_mem_supportWith_pure hout
    subst heq
    exact Nat.zero_le _

-- Positive end-to-end `CallerFamily.compose` witness with `Out := List Bool` outputting a `k`-bit
-- string at parameter `k`.
example :
    let real := uPort.sum (yPort.sum uPort)
    (∀ k, ((kBitCaller.prog k k ∅).handle (.inl (0, [])) |>.run ()) =
        pure (some (List.replicate k true), ()) ∧
      (List.replicate k true).length = k) ∧
    Global.EmulatesOn (d := LiveQPT.reserve dep callerPos) unitSetup
      (Global.Profile.all
        (RoutedPort.withControl (L := uNet.lend) xPort.word xPort.lend uPres real.word real.lend))
      (Global.Profile.all
        (RoutedPort.withControl (L := uNet.lend) xPort.word xPort.lend uPres real.word real.lend))
      (kBitCaller.deploy uNet uPres uPort unitChild)
      (kBitCaller.deploy uNet uPres uPort unitChild) := by
  refine ⟨fun k => ⟨rfl, List.length_replicate⟩, ?_⟩
  refine kBitCaller.compose uNet uPres kBitCaller_isQPT kBitCaller_replyBounded
    (fun _ => Set.disjoint_singleton.mpr Bool.false_ne_true)
    (WordPort.computable_partyIndex msgPort)
    (UniformNormalization.const _) (ComputableInPolyTime.const 0)
    (HasLendCard.netSum (a := yPort.word) (b := uPort.word) (ca := yPort.count) (cb := uPort.count)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0))
    ?_ rfl (Polynomial.C 0) (fun _ _ _ => by rw [Polynomial.eval_C]; exact Nat.le_refl 0)
  intro A hA
  refine ⟨A, hA, fun _ _ h => h, fun _ _ _ _ _ => ?_⟩
  simp only [Game.advantage_self]
  exact negligible_zero

end VariableLengthCompose
end

end Computational

/-! ### Lifting classical certificates with growing lending widths

The forwarding machine issues an imported call for each request and lends no wires to it.
Its caller can still lend it `κ` wires. The coin store keeps its random growing state and
allows the same width at both ports, including zero at `κ = 0`.
-/

private abbrev wordRelay : QAdversary 1 (List Bool) (List Bool) (netSpec (List Bool) (List Bool))
    (fun _ _ => Fin 0) (fun κ _ => Fin κ) where
  Reg := fun _ => Empty
  machine κ _ := QMachine.ofMachine (fun _ => Fin 0) (fun _ => Fin κ)
    (Machine.id (netSpec (List Bool) (List Bool)))

private theorem wordRelay_isQPT :
    wordRelay.IsQPT (WordInterface.net msgPort) msgPort
      (cardI := fun _ _ => 0) (fun _ _ => Equiv.refl _)
      (cardA := fun κ _ => κ) (fun _ _ => Equiv.refl _) := by
  apply Machine.IsPPTFamily.toQ (Machine.isPPTFamily_id (WordInterface.net msgPort))
  unfold HasLendCard
  polytime

open DepWordInterface in
example :
    QMachine.IsQPTFamily (O := wordRelay.Reg)
      (fun κ C => (wordRelay κ C).liftRight (fun _ => Fin κ) (partySpec 1 Bool (List Bool)))
      (WordInterface.protocol (WordPort.party coinInputPort) msgPort)
      (WordInterface.exec (WordPort.party coinInputPort) msgPort)
      (lendSum (fun _ _ => Equiv.refl _) (fun _ _ => Equiv.refl _))
      (lendSum (fun _ _ => Equiv.refl _) (fun _ _ => Equiv.refl _)) := by
  apply wordRelay_isQPT.liftAdversary
  polytime

private theorem coinStore_toQ_isQPT :
    (coinStore.toQ (LP := fun κ _ => Fin κ) (LB := fun κ _ => Fin κ)).IsQPT
      coinPartyPort unitPort (cardP := fun κ _ => κ) (fun _ _ => Equiv.refl _)
      (cardB := fun κ _ => κ) (fun _ _ => Equiv.refl _) :=
  coinStore_isPPT.toQ _ _ (ComputableInPolyTime.fst encUnary encBits)
    (ComputableInPolyTime.fst encUnary encBits)

example :
    (coinStore.toQ (LP := fun κ _ => Fin κ) (LB := fun κ _ => Fin κ)).toQProtocol.IsQPT
      coinPartyPort unitPort (cardP := fun κ _ => κ) (fun _ _ => Equiv.refl _)
      (cardN := fun κ _ => κ) (fun _ _ => Equiv.refl _) :=
  coinStore_toQ_isQPT.toQProtocol

/-! ### Placing a single gate in a two-wire register with a new port -/

private noncomputable abbrev gateCall : ProbOracleComp
    (QPorts (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty) Unit :=
  ProbOracleComp.query (spec := QPorts (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
    (.inl ⟨1, Function.Embedding.refl _, .unitary Gate.hadamard⟩)

open FullParallel in
example (f : Fin 1 ↪ Fin 2) :
    let prog := ProbOracleComp.simulate
      (deviceAt (L := fun _ => Fin 0) (E := netSpec Unit Unit) f) gateCall
    OracleComp.QueriesSatisfy IsElementaryReq prog ∧
    IsOraclePPTOn encUnit encUnit (fun _ =>
      qLowerWith (.net unitPort) (lendCard := fun _ => 0) (fun _ => Equiv.refl _)
        Fin.valEmbedding 0 prog) := by
  intro prog
  have hh : Elementary Gate.hadamard := ⟨1, ⟨false, true, 0, []⟩, _, rfl, rfl⟩
  constructor
  · apply elementary_deviceAt
    exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hh
  · simp only [prog, qLowerWith_deviceAt]
    refine renameQuery_ppt ?_ _
    refine (DeviceProgram.isOraclePPTOn_gate (Operation := WordInterface.empty.Channel)
      encUnit (gateCodeAt Gate.hadamard (fun i => (f i).val))).of_eq fun _ => ?_
    rw [gateCall, qLowerWith_query_inl, lowerOp_unitary _ _ hh]
    rfl

/-! ### A reachable reply cap for two calls

Each call lends a wire, returns the old word and saves the request. The last request is two
bits long. Its value stays in the final state, so only the preceding one-bit word needs to fit.
A third call would exceed the cap.
-/

private abbrev store : QMachine (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty
    (fun _ => Fin 1) (netSpec (List Bool) (List Bool)) where
  State := List Bool
  init := pure []
  handle q s := pure (s, q)

private abbrev StorePorts :=
  QPorts (Fin 1) (fun _ => Fin 1) (netSpec (List Bool) (List Bool))

private abbrev calls : ProbOracleComp StorePorts (List Bool) := do
  let _ ← ProbOracleComp.query (spec := StorePorts) (.inr ⟨[true], Function.Embedding.refl _⟩)
  ProbOracleComp.query (spec := StorePorts) (.inr ⟨[false, true], Function.Embedding.refl _⟩)

variable {σ : Type} (world : σ)
  (oracle : (DeviceOperation ⊕ WordInterface.empty.Channel) × List Bool → StateT σ PMF (List Bool))

example :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (qLinkHandleWith (List.take 1) (fun _ _ => store) WordInterface.empty
              (.net msgPort) (cardI := fun _ _ => 0) (fun _ i => i.elim)
              (cardE := fun _ _ => 1) (fun _ _ => Equiv.refl _) (fun _ => Fin.valEmbedding)
              (fun _ _ => bitsWordCodec) (⟨0, 0, ∅⟩ : PPTParam 1)))
          (qLowerWith (.net msgPort) (lendCard := fun _ => 1) (fun _ => Equiv.refl _)
            Fin.valEmbedding 1 calls)).run []) world =
      PMF.pure (([true], [false, true]), world) := by
  refine (runWith_qLinkHandleWith_of_repliesFit (List.take 1) (by simp)
    (fun _ _ => store) WordInterface.empty (.net msgPort)
    (cardI := fun _ _ => 0) (fun _ i => i.elim)
    (cardE := fun _ _ => 1) (fun _ _ => Equiv.refl _) (fun _ => Fin.valEmbedding)
    (fun _ _ => bitsWordCodec) (⟨0, 0, ∅⟩ : PPTParam 1) 1 Fin.valEmbedding calls
    oracle [] world ?_).trans ?_
  · refine .query ?_ fun x hx => ?_
    · intro x hx
      change x ∈ (PMF.pure (([], [true]), world)).support at hx
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      exact Nat.zero_le _
    change x ∈ (PMF.pure (([], [true]), world)).support at hx
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
    refine .query ?_ fun y _ => .pure _ _ _
    intro y hy
    change y ∈ (PMF.pure (([true], [false, true]), world)).support at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact Nat.le_refl 1
  · exact PMF.pure_map _ _

/-! ### Absorbing the echo adversary alongside a growing port

The caller sends all its auxiliary input to the echo adversary on the right, so its
reachable cap grows with that input. The port on the left still lends `κ` wires.
-/

section Absorption

open DepWordInterface
open scoped Cslib.OracleSpec

private noncomputable abbrev auxCaller :
    DepQEnvironmentOn (fun κ => Sum.elim (fun _ : Bool => Fin κ) (fun _ => Fin 1))
      (fun _ => netSpec Bool (List Bool) ⊕ₒ netSpec (List Bool) (List Bool)) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog κ w := (fun r : List Bool => r.headD false) <$>
    ProbOracleComp.query (spec := QPorts (Fin 1)
      (Sum.elim (fun _ : Bool => Fin κ) (fun _ => Fin 1))
      (netSpec Bool (List Bool) ⊕ₒ netSpec (List Bool) (List Bool)))
      (.inr ⟨.inr w, Function.Embedding.refl _⟩)

example :
    (auxCaller.link (DepLift.machine echo.machine (fun _ => netSpec Bool (List Bool))
      (fun κ _ => Fin κ)) ∅).IsQPT (pass.sum (DepWordInterface.const WordInterface.empty))
      (lendSum passLend (cardR := fun _ _ => 0) (fun _ q => q.elim)) := by
  have hZ : auxCaller.IsQPT (pass.sum (DepWordInterface.const (WordInterface.net msgPort)))
      (lendSum passLend (cardR := fun _ _ => 1) (fun _ _ => Equiv.refl _)) := by
    refine ⟨fun _ => Fin.valEmbedding, ?_, ?_, fun _ _ => rfl⟩
    · have hreq : ComputableInPolyTime
          (fun e : EnvParam => encProd encBits (encList encUnary) (e.aux, [0]))
          encEnvParam encBits := by polytime
      have hq := IsOraclePPTOn.query_take (.inr (.inr ()) : DeviceOperation ⊕ (Unit ⊕ Unit))
        hreq (limit := EnvParam.replyBound) (by polytime)
      have hhead : ComputableInPolyTime (fun w => w.headD false) encBits encBool := by polytime
      exact hq.map hhead
    · intro κ z
      exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure _⟩
  refine hZ.absorbAdversary_of_reachable (.const (WordInterface.net coinInputPort))
    (by unfold HasLendCard; polytime) echo_isQPT ∅ ?_
  refine ⟨fun e => e.aux.length, by polytime, ?_⟩
  intro e pos σ oracle world s _
  refine .query ?_ fun x _ => .pure _ _ _
  intro x hx
  change x ∈ (PMF.pure ((e.aux, s), world)).support at hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  exact Nat.le_refl _

/-! The echo handler itself has no bound depending only on the activation parameters. -/

example :
    ¬ QMachine.IsReplyBounded echo.machine WordInterface.empty (.net msgPort)
      (cardI := fun _ _ => 0) (fun _ i => i.elim) := by
  rintro ⟨bound, _, hb⟩
  let p : PPTParam 1 := ⟨0, 0, ∅⟩
  let w := List.replicate (bound p + 1) true
  have h := hb p w (WirePos.frame Fin.valEmbedding 1 (Equiv.refl _)) PUnit.unit (w, PUnit.unit)
  have hlen : w.length ≤ bound p := h rfl
  simp [w] at hlen

end Absorption

/-! ### A strict-QPT link under a caller-specific cap

The echo machine accepts and returns arbitrary words. This caller only asks it for one
bit, lending one wire. A one-bit cap works although the machine itself has no global
reply bound independent of the request.
-/

private noncomputable abbrev bitCaller :
    QEnvironmentOn (fun _ _ => Fin 1) (netSpec (List Bool) (List Bool)) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog _ _ := (fun w => w.headD false) <$>
    ProbOracleComp.query (spec := StorePorts) (.inr ⟨[true], Function.Embedding.refl _⟩)

example : (bitCaller.link echo.machine ∅).IsQPT WordInterface.empty
    (cardS := fun _ _ => 0) (fun _ i => i.elim) := by
  have hZ : bitCaller.IsQPT (.net msgPort)
      (cardS := fun _ _ => 1) (fun _ _ => Equiv.refl _) := by
    refine ⟨fun _ => Fin.valEmbedding, ?_, ?_, fun _ _ => rfl⟩
    · have hq := IsOraclePPTOn.query_take (.inr () : DeviceOperation ⊕ Unit)
        (ComputableInPolyTime.const (encIn := encEnvParam)
          (encOut := encBits) (encProd encBits (encList encUnary) ([true], [0])))
        (limit := EnvParam.replyBound) (by polytime)
      have hhead : ComputableInPolyTime (fun w => w.headD false) encBits encBool := by polytime
      exact hq.map hhead
    · intro κ z
      simp only [DepQEnvironmentOn.ofFixed, bitCaller, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial
  apply hZ.link_of_reachable echo_isQPT ∅
  refine ⟨fun _ => 1, ComputableInPolyTime.const 1, ?_⟩
  intro e pos σ oracle world s _
  refine .query ?_ fun x _ => .pure _ _ _
  intro x hx
  change x ∈ (PMF.pure (([true], s), world)).support at hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  exact Nat.le_refl 1

/-! ### Composing two word relays

Both handlers forward arbitrary words. The middle port admits replies of every length.
The inner relay forwards only the prefix returned by the lowered external query.
The caller may lend the outer relay a register of size equal to the security parameter.
-/

private abbrev activationRelay (w : ℕ → ℕ) (κ : ℕ) (_ : Finset (Fin 1)) :=
  QMachine.ofMachine (fun _ => Fin 0) (fun _ => Fin (w κ))
    (Machine.id (netSpec (List Bool) (List Bool)))

private abbrev relays := fun κ C =>
  (activationRelay id κ C).comp (activationRelay (fun _ => 0) κ C)

private theorem relay_reply_bound (w : ℕ → ℕ) :
    QMachine.IsReplyBounded (activationRelay w) (.net msgPort) (.net msgPort)
      (cardI := fun _ _ => 0) (fun _ _ => Equiv.refl _) :=
  (Machine.isReplyBounded_id (n := 1) (.net msgPort)).toQ (fun _ _ => Equiv.refl _)

-- The relays leave their state unchanged, so a threshold of zero suffices.
example : QMachine.IsQPTFamily relays (.net msgPort) (.net msgPort)
    (cardI := fun _ _ => 0) (fun _ _ => Equiv.refl _)
    (cardE := fun κ _ => κ) (fun _ _ => Equiv.refl _) := by
  have h := Machine.isPPTFamily_id (n := 1) (.net msgPort)
  obtain ⟨a⟩ := h.toQ (LI := fun _ _ => Fin 0) (fun _ _ => Equiv.refl _)
    (LE := fun κ _ => Fin κ)
    (cardE := fun κ _ => κ) (fun _ _ => Equiv.refl _) (by
      unfold HasLendCard
      polytime)
  obtain ⟨b⟩ := h.toQ (LI := fun _ _ => Fin 0) (fun _ _ => Equiv.refl _)
    (LE := fun _ _ => Fin 0) (fun _ _ => Equiv.refl _) (ComputableInPolyTime.const 0)
  refine ⟨a.compOfBoundedState b (relay_reply_bound _) (fun _ => 0) (PolyBounded.const 0) ?_⟩
  intro p _ _ s y _
  exact le_max_right 0 ((b.codec p.secParam p.corrupted).enc s).length

-- Supported replies stay bounded even though the middle port carries arbitrary words.
example : QMachine.IsReplyBounded relays (.net msgPort) (.net msgPort)
    (cardI := fun _ _ => 0) (fun _ _ => Equiv.refl _) :=
  (relay_reply_bound id).comp (relay_reply_bound (fun _ => 0))

/-! ### Attaching a one-call controller

Use the one-party forwarding adversary as a controller on the same routed network.
The controller has an imported-call budget of one and fails budget zero.
The pair itself still has bounded growth and its two state words use the product codec.
-/

namespace Computational

private abbrev controller : Controller boundaryBit networkBit networkBit (fun _ _ => Empty) :=
  fun k => (attacker k).machine

example : ¬ ImportedBound (controller 0 0 ∅) 0 := by
  intro h
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inr true) ())).1

example :
    (Profile.importBounded w).Eligible
      (Adversary.attach (B := boundaryBit) (N := networkBit) (N' := networkBit)
        attacker controller) ∧
    ∃ (m : DepQPTCertificate (fun k C => controller k k C) w.words w.words w.lend w.lend)
      (pair : DepQPTCertificate (fun k C => (controller k k C).comp (controller k k C))
        w.words w.words w.lend w.lend),
      pair.BoundedGrowth ∧ pair.codec = DepQStateCodec.comp m.codec m.codec := by
  obtain ⟨q, hq⟩ := (Set.finite_range (fun x => (routedBit.query x).length)).bddAbove
  obtain ⟨m⟩ := attacker_eligible.1
  have hg := AsymComp.bounded_request_growth m (Polynomial.C q)
    (fun _ x => by rw [Polynomial.eval_C]; exact hq (Set.mem_range_self x))
  obtain ⟨p, hp⟩ := attacker_eligible.importBounded.2.2
  have hr := attacker_eligible.2.1
  exact ⟨Profile.Eligible.attach (A := attacker) (w := w) (w' := w)
    attacker_eligible.importBounded controller hr ⟨m, hg⟩ p hp, m, _,
    hg.compOfImportedBound hr hg p hp, m.compOfImportedBound_codec m hr hg p hp⟩

-- The input-reading tester remains admissible when it runs the forwarding adversary.
example (C : Corruptions 1) :
    (Profile.all (B := dummyBoundary w) w).Tests (dummyAdversary w) C
      (absorbAdversary w C attacker reader) :=
  ⟨(reader_admitted C).absorb attacker_eligible attacker_eligible.2.1
    (.const (.net partyBit)) (ComputableInPolyTime.const 0) C, trivial⟩

-- The lifting rule supplies a simulator for every eligible adversary from one forwarder.
example (X : Family boundaryBit networkBit) :
    EmulatesOn (Profile.importBounded w) (Profile.importBounded w) X X := by
  have norm : w.words.UniformNormalization := .const (.net routedBit)
  have card : HasLendCard 1 w.words w.card := ComputableInPolyTime.const 0
  obtain ⟨m, hg, _⟩ := exists_forwardCertificate (lend := w.lend) norm card
  refine EmulatesOn.of_dummy (D := dummyAdversary w) (w := w) (w' := w)
    ?_ (dummyAdversary_replyBounded w norm) ⟨m, hg⟩ (.const (.net partyBit))
    (ComputableInPolyTime.const 0) 1 ?_
  · exact ⟨Profile.eligible_all_dummy w norm card,
      fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  · intro k C x s
    rw [Polynomial.eval_one]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

example : ¬ ImportedBound (dummyAdversary w 0 0 ∅) 0 := by
  intro h
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inr true) ())).1

-- A bounded witness suffices even when the final environment has no call budget.
example (X : Family boundaryBit networkBit) :
    ∃ S, Witness (Profile.all (B := dummyBoundary w) w) (Profile.all (B := dummyBoundary w) w)
      (X.onDummy w) (X.onDummy w) (dummyAdversary w) S ∧
      ∃ p, Adversary.ImportedCalls (B := dummyBoundary w) (N := networkBit) S p := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x => (routedBit.reply x).length)).bddAbove
  obtain ⟨s, hs⟩ := (Set.finite_range (fun x => (partyBit.reply x).length)).bddAbove
  refine dummy_of_bounded (w := w) (w' := w) (X := X) (F := X) (rel := Close)
    (Polynomial.C (s + r)) ?_ (.const (.net routedBit)) (ComputableInPolyTime.const 0) ?_
  · intro k q y
    rw [Polynomial.eval_C]
    cases q with
    | inl => exact (hs (Set.mem_range_self y)).trans (Nat.le_add_right _ _)
    | inr => exact (hr (Set.mem_range_self y)).trans (Nat.le_add_left _ _)
  · intro A ha
    exact ⟨A, ha.importBounded, fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩

private theorem forward_state :
    Adversary.CounterState (B := dummyBoundary w) w (dummyAdversary w) := by
  obtain ⟨m, hg, h⟩ := exists_forwardCertificate (n := 1) (lend := w.lend)
    (.const (.net routedBit)) (ComputableInPolyTime.const 0)
  exact ⟨m, hg, fun C => CounterCodec.Fits.bounded 0
    (by intro k s; rw [Polynomial.eval_zero]; exact (h k C s).le)⟩

-- The forwarding certificate is stable under a second input-reading relay.
example : Adversary.CounterState (B := dummyBoundary w) w
    (compSim (B := dummyBoundary w) (w := w) (dummyAdversary w) (dummyAdversary w)) := by
  have norm : w.words.UniformNormalization := .const (.net routedBit)
  exact forward_state.forward (dummyAdversary_replyBounded w norm) norm
    (ComputableInPolyTime.const 0)

-- The counter rule uses a forwarder and needs no imported-call bound on A.
example (X : Family boundaryBit networkBit) : EmulatesOn (Profile.all w) (Profile.all w) X X := by
  have norm : w.words.UniformNormalization := .const (.net routedBit)
  have card : HasLendCard 1 w.words w.card := ComputableInPolyTime.const 0
  have child : Witness (Profile.all (B := dummyBoundary w) w) (Profile.all (B := dummyBoundary w) w)
      (X.onDummy w) (X.onDummy w) (dummyAdversary w) (dummyAdversary w) :=
    ⟨Profile.eligible_all_dummy w norm card, fun _ _ hz => hz,
      fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩
  intro A ha
  refine ⟨_, child.of_dummy_counters_all forward_state ha
    (dummyAdversary_replyBounded w norm)
    (.const (.net partyBit)) (ComputableInPolyTime.const 0) ?_⟩
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x => (routedBit.reply x).length)).bddAbove
  exact ⟨fun _ => r, .const _, fun _ _ _ _ x _ => hr (Set.mem_range_self x.1)⟩

private def ticks : WordCodec ℕ where
  enc := encUnary
  decode := List.length
  decode_enc := by intro i; exact List.length_replicate

-- Two counters satisfy the representation condition even though no bound on raw
-- state width exists at any fixed security parameter.
example :
    CounterCodec.Fits (fun _ => ticks.prod ticks) ∧
      ∀ m : ℕ, ∃ s, m < ((ticks.prod ticks).enc s).length := by
  have h : CounterCodec.Fits (fun _ => ticks) := CounterCodec.Fits.counter (fun _ i => ⟨i, rfl⟩)
  refine ⟨h.prod h, fun m => ⟨(m, m), ?_⟩⟩
  change m < (encProd encUnary encUnary (m, m)).length
  rw [length_encProd, encUnary_apply, List.length_replicate]
  omega

end Computational

/-! ### A two-party coin toss against the forwarding adversary -/

namespace Computational.CoinTossing

-- The forwarder belongs to the source profile. At each corruption set, the resulting
-- simulator satisfies the security relation for a tester that reads its auxiliary input.
example (C : Corruptions 2) :
    let coinCtl : Presentation (fun _ (_ : Fin 2 × CoinTossInput) => Empty)
        (fun _ => netSpec (Fin 2 × CoinTossInput) (Option CoinTossOutput)) :=
      ⟨.const (.net coinTossPartyPort), fun _ _ => 0, noLend⟩
    let real := qCoinTossSource (L := fun _ _ _ => Empty) coinCtl
    let ideal := qCoinTossTarget (L := fun _ _ _ => Empty) coinCtl
    let p := Profile.all (B := dummyBoundary real.network) real.network
    let t := Profile.all (B := dummyBoundary real.network) ideal.network
    let X :=
      (Family.const qCoinTossProtocol coinTossPartyPort coinTossPartyPort noLend noLend).onDummy
        real.network
    let F :=
      (Family.const qCoinTossIdeal coinTossPartyPort coinTossPartyPort noLend noLend).onDummy
        real.network
    let Z := inputReader (dummyBoundary real.network)
    ∃ D, Witness p t X F (dummyAdversary real.network) D ∧
      p.Tests (dummyAdversary real.network) C Z ∧ t.Tests D C Z ∧
      Close (run X (dummyAdversary real.network) C Z) (run F D C Z) := by
  intro coinCtl real ideal p t X F Z
  have ha := Profile.eligible_all_dummy real.network (.const (.net coinTossRealNetPort))
    qCoinTossReal_lendCard
  have hz : p.Tests (dummyAdversary real.network) C Z :=
    ⟨(inputReader_admitted (B := dummyBoundary real.network) real.network
      (dummyAdversary real.network) C).1, trivial⟩
  obtain ⟨D, hD⟩ := qCoinToss_emulatesOn
    (L := fun _ _ => Sum.elim (fun _ => Empty) (fun _ => Empty)) real.network _ ha
  exact ⟨D, hD, hz, hD.carry C Z hz, hD.close C Z hz⟩

-- Specialize the growing-control theorem back to a fixed classical control port.
example {Q R : Type} (control : WordPort Q R) :
    let ctl : Presentation (fun _ (_ : Q) => Empty) (fun _ => netSpec Q R) :=
      ⟨DepWordInterface.const (WordInterface.net control), fun _ _ => 0, noLend⟩
    EmulatesOn (qCoinTossSource (L := fun _ _ _ => Empty) ctl)
      (qCoinTossTarget (L := fun _ _ _ => Empty) ctl)
      (Family.const qCoinTossProtocol coinTossPartyPort control noLend noLend)
      (Family.const qCoinTossIdeal coinTossPartyPort control noLend noLend) := by
  intro ctl
  exact qCoinToss_emulatesOn (L := fun _ _ _ => Empty) ctl

end Computational.CoinTossing

end Cslib.Crypto.Protocols.UC.Quantum

/-!
### One shared counter and an ordered loan

The environment lends two of its three wires. It can call the setup directly,
through the adversary or through a party. All three paths must reach the same
counter. On a gate request we also check the actual operation on the joint register.
-/

noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.SharedTest

open Cslib.Quantum
open scoped Cslib.OracleSpec

abbrev LG (_ : ℕ) (_ : Bool) := Fin 2
abbrev LP (_ : ℕ) (_ : Fin 1 × Unit) := Fin 2
abbrev LN (_ : ℕ) (_ : Unit) := Empty
abbrev LA (_ : ℕ) (_ : Bool) := Fin 2
abbrev Reply (_ : Bool) := ℕ
abbrev Device (V : Type) := QPorts V (fun _ : Empty => Empty) OracleSpec.empty

abbrev counter (op : QOp (Fin 2)) : QGlobalSetup LG Reply := fun _ => {
  State := ℕ
  init := pure 0
  handle b s := do
    if b then
      let _ ← ProbOracleComp.query (spec := Device (Empty ⊕ Fin 2))
        (.inl (op.map Function.Embedding.inr))
    pure (s, s + 1) }

abbrev party : QGlobalProtocol 1 Unit ℕ Unit Unit LG Reply (fun _ => Empty) LP LN :=
  fun _ _ => {
    State := ℕ
    init := pure 0
    handle
      | .inl _ => fun s => do
        let v ← ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin 2) (LG 0) Reply)
          (.inr ⟨false, Function.Embedding.inr⟩)
        pure (some v, s + 1)
      | .inr _ => fun s => pure ((), s) }

abbrev adv : QGlobalExecAdversary 1 Unit ℕ Unit Unit Bool ℕ LG Reply LP LN LA where
  Reg _ := Empty
  machine k _ := {
    State := ℕ
    init := pure 0
    handle b s := do
      let v ← ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin 2)
        (Sum.elim (Sum.elim (LP k) (LN k)) (LG k))
        (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR ℕ Unit) ⊕ₒ Reply))
        (.inr ⟨.inr b, Function.Embedding.inr⟩)
      pure (v, s + 1) }

abbrev Port := QPorts (Fin 3) (Sum.elim (Sum.elim (LP 0) (LA 0)) (LG 0))
  (execSpec 1 Unit ℕ Bool ℕ ⊕ₒ Reply)
abbrev Advice := DeviceState (Wires.card (Fin 3)) Unit Unit

variable (e : Fin 2 ↪ Fin 3) (op : QOp (Fin 2))

def probe : ProbOracleComp Port Bool := do
  let a ← ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)
  let b ← ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inr false), e⟩)
  let c ← ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inl (0, ())), e⟩)
  let d ← ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)
  return decide (a = 0 ∧ b = 1 ∧ c = some 2 ∧ d = 3)

def tester (ρ : Advice) : QGlobalEnvironment 1 Unit ℕ Bool ℕ LG Reply LP LA where
  Reg _ := Fin 3
  init _ _ := ρ
  prog _ _ := probe e

abbrev system := qgExecMachine (counter op) party adv 0 ∅

private theorem direct_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)) ((a, p), s) =
      pure (s, ((a, p), s + 1)) := rfl

private theorem adv_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inr false), e⟩)) ((a, p), s) =
      pure (s, ((a + 1, p), s + 1)) := rfl

private theorem party_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inl (0, ())), e⟩)) ((a, p), s) =
      pure (some s, ((a, p + 1), s + 1)) := rfl

/-- Only the adversary and the party advance their own counters. All four calls
advance the shared counter. -/
theorem schedule (a p : ℕ) :
    ((system op).host (Fin 3)).runFrom (probe e) ((a, p), 0) =
      pure (true, ((a + 1, p + 1), 4)) := by
  unfold probe
  erw [Machine.runFrom_bind, direct_run, pure_bind, Machine.runFrom_bind, adv_run, pure_bind,
    Machine.runFrom_bind, party_run, pure_bind, Machine.runFrom_bind, direct_run, pure_bind]
  rfl

-- The shared counter has the same trace for every initial environment state.
example (ρ : Advice) :
    qgExec (counter op) party adv ∅ (tester e ρ) 0 [] = PMF.pure true := by
  unfold qgExec
  change (system op).run (probe e) ρ = _
  erw [QMachine.run_of_init_pure (system op) _ _ (((0 : ℕ), (0 : ℕ)), 0) (by rfl)]
  erw [schedule]
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure]
  simp

-- The disabled party port cannot advance the setup counter, even with a nonempty loan.
example (a p s : ℕ) :
    let M := qgExecMachine (counter op) party adv 0 {0}
    (((M.host (Fin 3)).handle (.inr ⟨.inl (.inl (0, ())), e⟩)).run ((a, p), s)) =
      pure (none, ((a, p), s)) := by
  exact qgExecMachine_host_party_of_mem (counter op) party adv 0 {0} (i := 0) (by simp)
    () e ((a, p), s)

-- A reordered pair must reach the device in the same order, even for a nonsymmetric gate.
example (a p s : ℕ) :
    ((((system op).host (Fin 3)).handle (.inr ⟨.inr true, e⟩)).run ((a, p), s)) =
      (do
        let _ ← ProbOracleComp.query (spec := Device (Fin 3 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
          (.inl (op.map (e.trans Function.Embedding.inl)))
        pure (s, ((a, p), s + 1))) := by
  rfl

-- Relaying the same operation through the adversary also advances its local counter.
example (a p s : ℕ) :
    ((((system op).host (Fin 3)).handle (.inr ⟨.inl (.inr true), e⟩)).run ((a, p), s)) =
      (do
        let _ ← ProbOracleComp.query (spec := Device (Fin 3 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
          (.inl (op.map (e.trans Function.Embedding.inl)))
        pure (s, ((a + 1, p), s + 1))) := by
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.SharedTest

namespace Cslib.Crypto.Protocols.UC.Quantum

variable {n : ℕ} {In Out NQ NR AQ AR : Type}

-- Both orders of adding an empty setup and lifting a classical execution agree.
example (π : Protocol n In Out NQ NR)
    (A : ExecAdversary n In Out NQ NR AQ AR) (C : Finset (Fin n))
    (Z : Environment n In Out AQ AR) (κ : ℕ) (z : List Bool) :
    qgExec UC.Ambient.emptySetup.toQ (GlobalProtocol.toQ π)
      (GlobalExecAdversary.toQ (UC.Ambient.adversary OracleSpec.empty A)) C
      (UC.Ambient.environment OracleSpec.empty Z).toQ κ z =
    qgExec LocalAmbient.emptySetup
      (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
      (LocalAmbient.adversary (A.toQ (LAdv := fun _ _ => Empty))) C
      (LocalAmbient.environment Z.toQ) κ z := by
  rw [qgExec_ofMachine, UC.Ambient.globalExec_empty, LocalAmbient.qgExec_empty, qExec_ofMachine]

end Cslib.Crypto.Protocols.UC.Quantum

end
