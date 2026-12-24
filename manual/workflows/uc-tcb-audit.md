# Audit a UC security claim

Universal Composability (UC) theorems in `CslibFrontier/Crypto/Protocols/UC/` prove protocol
emulation inside a specific Lean execution model. Lean's kernel checks that proofs follow from
those definitions, not that the definitions match a paper's interactive Turing machine (ITM) model
or a concrete deployment.

This procedure lives in `manual/workflows/` because `manual/programs-crypto-and-probability/`
(including its frozen November 2026 UC reference section in
[protocols-and-privacy.md](../programs-crypto-and-probability/protocols-and-privacy.md#universal-composability-with-static-corruptions))
is frozen under [CONTRIBUTING.md](../../CONTRIBUTING.md#maintaining-the-manuals) and
[MAINTAINING.md](../MAINTAINING.md). Use this page to identify a theorem's Trusted Computing Base
(TCB), read its predicates in plain cryptography, check deviations from [Canetti][canetti20], and
verify assumptions locally. When authoring new UC `PPTCertificate` and simulator proofs, see
[Certify strict PPT and UC oracle handlers](probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers).

The UC stack builds two security layers over one shared pull-based machine core
([Machine.lean](../../CslibFrontier/Crypto/Protocols/UC/Machine.lean),
[Linking.lean](../../CslibFrontier/Crypto/Protocols/UC/Linking.lean),
[Execution.lean](../../CslibFrontier/Crypto/Protocols/UC/Execution.lean)), with
[DummyAdversary.lean](../../CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean),
[Composition.lean](../../CslibFrontier/Crypto/Protocols/UC/Composition.lean),
[JointState.lean](../../CslibFrontier/Crypto/Protocols/UC/JointState.lean), and
[HybridFunctionality.lean](../../CslibFrontier/Crypto/Protocols/UC/HybridFunctionality.lean)
shared across both layers:

- **Call-bounded statistical port layer** (`EmulatesWithin`, `Emulates`, `RealizesWithin`,
  `Realizes`, plus multi-session, dynamic-SID, adaptive, global-setup, and push extensions): bounds
  oracle and coin calls (`Protocol.PolyBounded` and `Adversary.PolyBounded` bound `init` and each
  activation via `Machine.IsBounded`; `Environment.PolyBounded` bounds total calls across `Z κ z`),
  leaving local computation, state size, and message lengths unbounded for adversaries,
  environments, and simulators alike.
- **Computational word-port strict-PPT layer** (`Computational.EmulatesOn`, `Computational.Witness`):
  quantifies over uniform strict-PPT adversaries (`Adversary.IsPPT`), environments
  (`Environment.IsPPT`), and auxiliary-input samplers (enforced by `Computational.Close`), subject
  to explicit endpoint `Profile` predicates. For unrestricted profiles, start with
  [`Computational.Realizes`](../../CslibFrontier/Crypto/Protocols/UC/Realization.lean).
  Its `honest` field certifies the protocol's efficiency. Its `simulate` field shows which
  inputs the simulator may depend on. The theorem `Realizes.iff_emulatesOn` relates these
  fields to `Protocol.IsPPT` and `EmulatesOn` with `Profile.all` on both sides.

For computational quantum UC with authenticated global setup, start with
[`Quantum.Computational.Global.Realizes`](../../CslibFrontier/Crypto/Protocols/UC/Quantum/GlobalRealization.lean).
Check the deployment and the real and ideal network encodings. The same simulator must work for
all static corruption sets and all efficient environments with polynomial-width quantum advice.
Here `AdviceClose` allows every polynomial-length family of classical auxiliary words. The advice
may depend on the word. The honest certificate covers the protocol's native handlers. Check
reachable reply bounds separately before claiming a runtime for the linked execution.

For a shared quantum random oracle, check the [resource](../../CslibFrontier/Crypto/Protocols/UC/Quantum/ProgrammableRO.lean)
at two boundaries. The classical caller stamp authorizes writes. Only the controller for a
session can change that session's entries. A read can span sessions in superposition.
`runWith_eval` keeps the caller's reference system, while `basis_read` compares a basis query
with a classical read from a fixed cache, including the resulting table. The call count in
`resource_isBounded` does not bound the cost of storing that table.

The [ideal wrapper](../../CslibFrontier/Crypto/Protocols/UC/Quantum/ProgrammingWrapper.lean)
lets the simulator supply updates through the functionality's control port. The wrapper fixes
the session. Its controller remains inaccessible to direct adversary calls even under full
party corruption. The [two-session execution](../../CslibFrontierTests/Crypto/UCQuantumAuthenticated.lean)
checks a rejected direct write, a forwarded write and a foreign controller's updates between
coherent reads. Ordinary delivery still uses the original functionality.

The [routed setup](../../CslibFrontier/Crypto/Protocols/UC/Quantum/RoutedSetup.lean)
samples one immutable table per target domain and one for the other sessions. Check
`Memory.project_program` for the reply and log update, and `routed_runEq` for equality
from initialization through adaptive calls. The test also measures a reply and writes the
result in another session before a second query. These results concern logical gates.
Counting gates or estimating the runtime of a log lookup requires a separate argument.

Neither layer is proved equivalent to Canetti's ITM UC model ([Canetti][canetti20], Definition 9),
and no implication in either direction is claimed. Formal assumption records for UC predicates live
in both
[Zero knowledge, commitments and protocols](../programs-crypto-and-probability/assumptions.md#zero-knowledge-commitments-and-protocols)
and [Generic vocabulary](../programs-crypto-and-probability/assumptions.md#generic-vocabulary).

```mermaid
flowchart TB
core["Core pull machine and budgets<br/>Machine, Linking, Execution"]
call["Call-bounded emulation and composition<br/>Emulation, DummyAdversary, Composition"]
ext["Optional extensions<br/>MultiSession, DynamicMultiSession, JointState, HybridFunctionality,<br/>Adaptive, AdaptiveStorage, GlobalSetup, DistributedProtocol, TypedPush, Quantum"]
word["Word-port PPT boundary<br/>WordInterface, PPT, PPT.Link, PPT.Wrappers, PPT.Composition"]
comp["Computational layer<br/>Computational.Profile, Witness, EmulatesOn"]
core -->|"defines Emulates, dummyAdversary, compose"| call
core -->|"builds TypedPush.ucTypedPushSystem on Execution"| ext
call -->|"extends sessions, joint state, adaptive, global setup"| ext
core -->|"lowers typed ports with total decoders"| word
call -->|"supplies HybridProtocol, routeCorrupt, hybridWrap"| word
core -->|"supplies Protocol, exec, liftAdversary"| comp
call -->|"supplies HybridProtocol, absorbHybrid, absorbAdversary"| comp
word -->|"supplies WordPort, IsPPT, ReplyCap"| comp
```

Each arrow above denotes a direct definitional dependency ("builds its definitions on"), not an
implication between security notions or a runtime theorem. In theorem statements (beyond
definitions), `Composition.lean` supplies `compose` for `Emulates.compose` on the call-bounded side
(with `absorbHybrid` and `hybridSim` used in its proof), while in
`Computational.oneChild_of_emulates`, `compose` enters the conclusion
(`EmulatesOn ... (compose P X) (compose P F)`) and `hybridSim`, `compSim`, `dummyAdversary`, and
`innerTester` (unfolding `absorbHybrid` and `absorbAdversary`) enter the hypotheses (`sim`,
`absorb`, `carry`); in `Computational.oneChildWitness`, `compose`, `compSim`, and `hybridSim` enter
the conclusion (with `hybridSim`, `compSim`, `dummyAdversary`, and `innerTester` in the
hypotheses). Two modules in `Optional extensions`—`JointState.lean` and `HybridFunctionality.lean`—also
enter the statement TCB of merged computational `EmulatesOn` headlines (`JointStateSignature`,
`UCJointStateCRS` (`jucCRS_emulatesOn_admissible_of_ddh`), and `UCSignature`).

## Follow the audit checklist

To triage any UC headline theorem, open only the definitions in its unfolding chain and check six
items:

1. **Check the security layer.** Distinguish `Computational.EmulatesOn` / `Computational.Witness`
   (uniform strict PPT), `Realizes` / `Emulates` (call-bounded statistical with computationally
   unbounded simulators), `AdaptiveEmulates` / `GRealizes` (call-bounded extensions), and concrete
   advantage reductions (such as `advantage_oprf_le_bad`)
   that carry no PPT reduction witness yet.
2. **Unfold `Profile.adversary` and `Profile.tester`.** For `Computational.EmulatesOn` or
   `Computational.Witness`, read the source and target `Profile` definitions (`Certificates.lean`,
   `Hybrid.lean`, or `Realize.lean`). Check whether `adversary` is `fun _ => True` and `tester` is
   `fun _ _ _ => True`, or whether either adds restrictions (`SteadyAdversaryAdmissible`,
   `DhAdversaryAdmissible`, `JucSigAdversaryAdmissible`, `Computational.AdversaryCap`,
   `Computational.ProtocolCap`, `Computational.ExecCap`). Check whether a companion dummy-adversary witness (such as
   `dhDummyWitness_of_ddh` with `dhSource_tests_dummy`) lifts the tester restriction against
   `dummyAdversary`.
3. **Inspect corruption behavior and inter-party isolation.** `corruptRouter` only redirects
   party-port I/O for `i ∈ C`; key exposure or Byzantine control exists only where `π κ C` or
   `F.init κ C` explicitly branches on `C` (contrast `sigProtocol` and `pkeProtocol`, where
   corrupted key owner `0 ∈ C` neither learns `sk`/key-generation coins nor chooses `pk`, and
   `pkeProtocol` likewise seals encryption coins when `C = {1}`, with
   `aeProtocol`, where any nonempty `C` exposes the shared key). Because a monolithic `Protocol` is
   one `Machine`, Lean types do not stop party `i`'s handler from reading party `j`'s state; verify
   in `π` that honest parties communicate only over the modelled channel.
4. **Separate pull scaffolding and check completeness.** Functionalities add pull actions (`poll`,
   `deliver`, `release`, `arm`, `abort`) absent from push-model diagrams. Check a companion
   honest-run completeness theorem (e.g., `eval_exec_sigmaZKHonestEnv`,
   `eval_exec_pvwOT_honest_complete`, `eval_exec_pvwOT_honest_complete_ideal`), which rules out a never-delivering or always-aborting
   protocol. The [typed method examples](../../CslibFrontierTests/Crypto/UCFunctionalityMethods.lean)
   show how to read the party and scheduling rules for commitment, OT and coin tossing.
   For each example, a Lean proof identifies the entire functionality with its library definition.
   In particular, compare what the scheduler can learn before delivery in OT and coin tossing.
5. **Check setup locality and composition premises.** Confirm whether hybrids are local and
   simulator-programmable (`fcrs`, `fro`, `froDyadic`, `fcom`, `fauth`, `fauthDuplex`, `fke`, `fot`,
   `fsig`) or shared without interposition (`GlobalSetup`). For `Computational.oneChild_of_emulates`,
   inspect the `sim`, `absorb`, and `carry` hypotheses (when `absorb` is discharged via
   `Computational.innerTester_ppt_of_cuts`, also check `HybridProtocol.IsPPT`, `AdversaryCap`, and
   `ParentCap`).
6. **Check hardness assumptions and honest-protocol PPT.** Verify every hardness premise in
   [assumptions.md](../programs-crypto-and-probability/assumptions.md) (`standard` vs. `novel` and
   setup-law caveats). `Computational.EmulatesOn` certifies `A`, `S`, `Z`, and the auxiliary-input
   sampler; honest protocol runtime (`Protocol.IsPPT`, `IdealFunctionality.IsPPT`) is separate.

## Read the TCB glossary and boundary

A UC theorem's meaning depends solely on the **definitions** (never theorems) in its unfolding
chain, plus the external foundations below.

| File | Core TCB definitions | Plain-English meaning |
|---|---|---|
| [Machine.lean](../../CslibFrontier/Crypto/Protocols/UC/Machine.lean) | `Machine`, `handler`, `runFrom`, `link`, `comp`, `id`, `closeProgram`, `run`, `IsBounded` | Stateful probabilistic package exporting `E` and importing `I`; `comp` stacks machines, `link`/`run` execute a caller against one, `IsBounded` bounds `init` and per-activation calls. |
| [Linking.lean](../../CslibFrontier/Crypto/Protocols/UC/Linking.lean) | `Machine.liftRightProgram`, `Machine.liftRight` | Lifts a right-port program or machine past a pass-through left port; unfolds inside `liftNet`, `liftAdversary`, and `execMachine`. |
| [Execution.lean](../../CslibFrontier/Crypto/Protocols/UC/Execution.lean) | `partySpec`, `netSpec`, `protocolSpec`, `execSpec`, `Protocol`, `IdealFunctionality`, `IdealFunctionality.toProtocol`, `Adversary`, `Environment`, `RoutedNetQ`, `RoutedNetR`, `ExecAdversary`, `routeNet`, `corruptRouter`, `liftNet`, `liftAdversary`, `execMachine`, `exec`, `advantage`, `Protocol.PolyBounded`, `Adversary.PolyBounded`, `Environment.PolyBounded`, `SimPolyBound` | Pull-based `n`-party static-corruption execution: `corruptRouter C` routes honest party ports to `Z` and corrupted ones to `A`; `exec` runs `Z κ z` against `execMachine`; `advantage` is `Game.advantage` of two `exec` laws. |
| [Emulation.lean](../../CslibFrontier/Crypto/Protocols/UC/Emulation.lean) | `EmulatesWithin`, `RealizesWithin`, `Emulates`, `Realizes` | Call-bounded emulation: every `Adversary.PolyBounded` adversary `A` has an `Adversary.PolyBounded` (unbounded-time) simulator `S` with concrete or negligible advantage for all `Environment.PolyBounded` `Z`, `C`, and `z`. `Realizes` targets `IdealFunctionality.toProtocol`. |
| [DummyAdversary.lean](../../CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean) | `dummyAdversary`, `compSim`, `absorbAdversary`, `absorbPoly`, `compSimPoly`, `EmulatesDummyWithin`, `EmulatesBlackBoxWithin`, `EmulatesDummy` | Forwarding adversary (`Machine.id`), black-box simulator (`A` over dummy simulator), and environment absorbing `A` internally. |
| [Composition.lean](../../CslibFrontier/Crypto/Protocols/UC/Composition.lean) | `HybridProtocol`, `HybridProtocol.PolyBounded`, `hybridWrap`, `routeCorrupt`, `compose`, `absorbHybrid`, `hybridSim` | Single-subroutine hybrid protocol and replacement `compose ρ σ`, wiring `σ` behind `corruptRouter C` beside `ρ`'s network port. |
| [WordInterface.lean](../../CslibFrontier/Crypto/Protocols/UC/WordInterface.lean) | `WordPort`, `WordPort.party`, `WordInterface`, `WordInterface.protocol`, `WordInterface.exec`, `WordInterface.lowerQuery`, `ProbOracleComp.lowerWith` | Total polynomial-time bit-string codecs for typed ports; `lowerQuery` and `lowerWith` truncate incoming word replies to a prefix bound before decoding. |
| [PPT.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT.lean) | `PPTParam`, `encPPTParam`, `EnvParam`, `encEnvParam`, `WordCodec`, `StateCodec`, `wordHandle`, `PPTCertificate`, `Machine.IsPPTFamily`, `Protocol.IsPPT`, `Adversary.IsPPT`, `Environment.IsPPT`, `IdealFunctionality.PPTCertificate`, `IdealFunctionality.IsPPT` | Uniform strict-PPT certificates on encoded states and requests (`encPPTParam`, `encEnvParam` fix clock inputs), requiring polynomial-time state renormalization and additive per-activation state growth (`PPTCertificate.growth`). |
| [PPT/Link.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean), [PPT/Wrappers.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT/Wrappers.lean), [PPT/Composition.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean) | `Machine.IsReplyBounded`, `RepliesFitOn`, `Computational.ReplyCap`, `HybridProtocol.IsPPT`, `WordInterface.requestCost`, `SteadyAdversaryAdmissible` | Reply caps preventing truncation under linking (`IsReplyBounded` over all states vs. reachable `ReplyCap`), hybrid PPT, and steady-growth adversary admission. |
| [Computational.lean](../../CslibFrontier/Crypto/Protocols/UC/Computational.lean) | `Sampler`, `Run`, `sampled`, `Close`, `Profile`, `Profile.Eligible`, `Profile.Tests`, `Witness`, `EmulatesOn`, `innerTester`, `outerNetPort`, `AdversaryCap`, `ParentCap` | `Sampler` abbreviates `ℕ → ProbComp (List Bool)`; `Close` enforces uniform strict-PPT samplers via `sampled`; `Profile` adds `adversary`/`tester` gates; `EmulatesOn` gives `∀ A, p.Eligible control A → ∃ S, Witness ... A S`. |
| Target construction files | Functionality, [FirstWriteTable.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTable.lean) (`insertTableIfAbsent`), protocol, `Profile`, `Ports.lean`, [PortCodec.lean](../../CslibFrontier/Crypto/Protocols/UC/PortCodec.lean) (`WordPort.ofDecoder`, `WordPort.ofEquiv`, `WordCodec.ofDecoder`, codec elaborators) | Specific ideal box, real protocol, profiles, and port encodings (inspect generated `Ports.lean` decoders via `#print` or `PortCodec.lean`). `CRSCommitment`'s `fixedCRSRun` is certified uniform strict PPT by `isPPT_fixedCRSRun` in [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Realize.lean), and `UCObliviousTransfer`'s `pvwDDHDistinguisherSampled` is certified uniform strict PPT by `isPPT_pvwDDHDistinguisherSampled` in [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean). |

- **External TCB foundations (outside `UC/`):** [Game.lean](../../CslibFrontier/Crypto/Game.lean)
  (`Game.advantage`, `Game.Indistinguishable`), upstream `Cslib.Crypto.Negligible` (`Negligible`,
  re-exported with `fun_prop` automation via [Negligible.lean](../../CslibFrontier/Crypto/Negligible.lean)),
  [Basic.lean](../../CslibFrontier/Languages/Probabilistic/Basic.lean) (`ProbComp`, `ProbComp.eval`,
  `OracleComp.evalWith`), [Oracle.lean](../../CslibFrontier/Languages/Probabilistic/Oracle.lean)
  (`ProbOracleComp`), [Semantics.lean](../../CslibFrontier/Languages/Probabilistic/Semantics.lean)
  (`OracleComp.supportWith`, `OracleComp.support`, `OracleComp.runWith`),
  [QueryCount.lean](../../CslibFrontier/Languages/Probabilistic/QueryCount.lean)
  (`OracleComp.IsQueryBounded`, `OracleComp.IsCostBounded`),
  [PPT.lean](../../CslibFrontier/Computability/Probabilistic/PPT.lean) (`IsPPTOn`),
  [Oracle.lean](../../CslibFrontier/Computability/Probabilistic/Oracle.lean) (`IsOraclePPTOn`),
  [PolyTime.lean](../../CslibFrontier/Computability/Machines/Turing/MultiTape/PolyTime.lean)
  (`Turing.MultiTapeTM.ComputableInPolyTime`),
  [Decoder/Basic.lean](../../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Decoder/Basic.lean)
  (`Turing.MultiTapeTM.Decoder`), and the hardness definitions in
  [assumptions.md](../programs-crypto-and-probability/assumptions.md).
- **Shared extension TCBs (also entering merged computational `EmulatesOn` headlines):**
  [JointState.lean](../../CslibFrontier/Crypto/Protocols/UC/JointState.lean) (`SubSessionInput`,
  `SubSessionBackdoor`, and `IdealFunctionality.multiSession`, unfolding `MultiSessionState` and
  `lazySessionStep` — enters `jucSigSource`, `jucSigTarget`, `jucSig_dummy_witness`, and
  `jucSig_emulatesOn_admissible`; `MultiHybridProtocol.toJoint` enters call-bounded JUC composition
  `jucSig_emulates_composeMulti`) and
  [HybridFunctionality.lean](../../CslibFrontier/Crypto/Protocols/UC/HybridFunctionality.lean)
  (`HybridFunctionality`, `HybridFunctionality.close` — unfolds inside `sigProtocol`, entering
  `sig_emulatesOn`, `sig_dummy_witness`, and `eufCma_of_emulatesOn`).
- **Optional call-bounded-only extension TCBs (read only when a theorem uses them):**
  [MultiSession.lean](../../CslibFrontier/Crypto/Protocols/UC/MultiSession.lean),
  [DynamicMultiSession.lean](../../CslibFrontier/Crypto/Protocols/UC/DynamicMultiSession.lean),
  [Adaptive.lean](../../CslibFrontier/Crypto/Protocols/UC/Adaptive.lean),
  [AdaptiveStorage.lean](../../CslibFrontier/Crypto/Protocols/UC/AdaptiveStorage.lean),
  [AdaptiveDummyAdversary.lean](../../CslibFrontier/Crypto/Protocols/UC/AdaptiveDummyAdversary.lean),
  [AdaptiveComposition.lean](../../CslibFrontier/Crypto/Protocols/UC/AdaptiveComposition.lean),
  [GlobalSetup.lean](../../CslibFrontier/Crypto/Protocols/UC/GlobalSetup.lean),
  [PullAdvance.lean](../../CslibFrontier/Crypto/Protocols/UC/PullAdvance.lean),
  `TypedPush/` ([Core.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean),
  [Link.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean),
  [Simulation.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/Simulation.lean),
  [ThreeRole.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean),
  [PullBridge.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean),
  [PullBridgeConcrete.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean)),
  `Quantum/` ([Device.lean](../../CslibFrontier/Crypto/Protocols/UC/Quantum/Device.lean),
  [Machine.lean](../../CslibFrontier/Crypto/Protocols/UC/Quantum/Machine.lean),
  [Combinators.lean](../../CslibFrontier/Crypto/Protocols/UC/Quantum/Combinators.lean),
  [Execution.lean](../../CslibFrontier/Crypto/Protocols/UC/Quantum/Execution.lean)), and
  [DistributedProtocol.lean](../../CslibFrontier/Crypto/Protocols/UC/DistributedProtocol.lean).
- **Proof-only UC modules (outside the statement TCB):**
  [KernelIntertwine.lean](../../CslibFrontier/Crypto/Protocols/UC/KernelIntertwine.lean),
  [PPT/Execution.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT/Execution.lean) (theorems only,
  zero definitions),
  [PPT/FiniteNetwork.lean](../../CslibFrontier/Crypto/Protocols/UC/PPT/FiniteNetwork.lean),
  [AdaptiveToStatic.lean](../../CslibFrontier/Crypto/Protocols/UC/AdaptiveToStatic.lean), and
  construction-internal proof files that define no type, protocol, simulator, distinguisher, or
  profile named in the headline.

## Compare with Canetti's ITM model

| Axis | Classical UC | `cslib-frontier` formalization | Open / not claimed |
|---|---|---|---|
| Scheduling | Single-token push ITMs transfer activation on external writes ([Canetti][canetti20]). | `Execution.lean` is **pull-based** (`Z` drives every activation). Separately, `TypedPush/` ([Core.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean), [Link.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean), [PullBridge.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean), [PullBridgeConcrete.lean](../../CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean)) provides a statically typed, local-port, fuel-bounded single-token push engine matching `exec` for the 3-role embedding (`Z`, `A`, monolithic `corruptRouter C (π κ C)`) under query bounds on `Z`, `A` and sufficient fuel (`eval_exec_ucTypedPushSystem`, `eval_run_ucTypedPushSystem_none_eq_zero`), and lifts call-bounded pull emulation (`typedPush_of_emulates`, `typedPush_of_emulatesWithin`) and query-bounded `Computational.Close` (`typedPush_of_close`) to embedded typed push systems. | Parties do not push to each other in `ucTypedPushSystem`; arbitrary native push adversaries/environments, push-to-pull converse, and PPT push stay open. |
| Resources and simulator power | Cumulative import-bounded PPT ITMs; simulators are PPT ([Canetti][canetti20], Definition 9 and Section 4.4). | (1) Call-bounded `Emulates`/`Realizes` bounds call counts only: **adversaries, environments, and simulators are computationally unbounded**, giving a weaker security guarantee than Canetti's Section 4.4 statistical UC with a PPT simulator because the simulator is unbounded ([Canetti][canetti20], Section 4.4). (2) The computational word-port layer combines `PPTCertificate` (`PPTParam.replyBound`, additive `growth`), `Environment.IsPPT` (`EnvParam.replyBound`), `PPT/Link.lean` (`IsReplyBounded`/`ReplyCap`), and `Computational.lean` (`Profile`). | No implication to or from ITM PPT; honest `Protocol.IsPPT` is separate from `EmulatesOn`; removing `Profile` restrictions stays open. |
| Auxiliary input | Non-uniform / arbitrary polynomial-length `z` ([Canetti][canetti20]). | Call-bounded `Emulates` quantifies over all `z : List Bool` with a `κ`-only call budget. Computational `Close` draws `z` from a **uniform strict-PPT sampler** (`IsPPTOn encUnary encBits`); `Environment.IsPPT` is uniform in `secParam + replyBound + aux.length`. | Non-uniform advice (`NonuniformlyIndistinguishable`) is not part of `EmulatesOn`. |
| Parties and isolation | Dynamic `(PID, SID)` ITIs with isolated tapes ([Canetti][canetti20], Section 3.1). | Fixed `Fin n` parties (`n ≥ 1`, i.e., `[NeZero n]`, is required by any total party `WordPort`) in one monolithic `Machine` per `(κ, C)`. Subroutine isolation holds by types, but **inter-party state isolation inside `Protocol` is not type-enforced** (`DistributedProtocol` shares `NetState` and has no merged construction client). | Dynamic party spawning, recursive ITI trees, and type-enforced inter-party channel isolation stay open. |
| Composition | Recursive dynamic-`SID` Theorem 22 for PPT ITMs ([Canetti][canetti20], Section 6.1, Corollaries 23–24, Section 6.3). | Call-bounded composition covers single-session (`Emulates.compose`), fixed `Fin m` homogeneous/heterogeneous (`composeMulti`, `composeFamily`), and depth-1 lazy dynamic `SID` (`composeDyn`). Computational `Computational.oneChild_of_emulates` is a conditional single-child rule (currently exercised only in `CslibFrontierTests/Crypto/UCComputational/`). | Multi-session or dynamic-`SID` computational PPT composition and nested dynamic sub-sessions stay open. |
| Joint state (JUC) | Push-model `F` extension tagging `(sid, ssid, v)` and notifying `A` of `ssid` ([Canetti and Rabin][canettirabin03], Theorem 1). | Pull-model lazy `IdealFunctionality.multiSession` / `multiSessionProtocol` returning untagged `Option SubOut` with `SubSessionBackdoor` (`JointState.lean`), fixed-`m` `MultiHybridProtocol.toJoint` (`Realizes.compose_toJoint`), and computational `jucSig_emulatesOn_admissible`. | Dynamic-`SID` JUC, push-model tagged outputs and `ssid` notifications, and adaptive JUC stay open. |
| Corruptions and erasures | Adaptive corruptions, write-once tapes, coin exposure, per-party granularity ([Canetti][canetti20], Sections 7.1, 7.1.1, 7.2). | Default `Execution.lean` and all computational constructions use **static** `C` via `corruptRouter`. Call-bounded `Adaptive.lean` adds `.static` (distinct from `Execution.lean`: `.status` stays active, and `.corrupt i` returns `none` for `i ∉ s.corrupted` and `some (P.corruptionReport κ i s)` for `i ∈ s.corrupted`) and `.adaptive` modes with global `recordSnapshot` traces; `AdaptiveComposition.lean` needs `ViewStableOnCorrupt`; `AdaptiveStorage.lean` (`withWriteOnce`) logs per-party inputs, outputs, `unifFin` draws, and post-views. | Adaptive computational PPT UC, per-party attribution of shared `init` coins, removing global `recordSnapshot` counts from `CorruptionReport.history`, and proactive/passive modes stay open. |
| Global setup | Shared global `G` directly accessible to `Z`, protocols, and adversaries ([Canetti, Dodis, Pass and Walfish][cdpw07]). | `fcrs` and `fro`/`froDyadic` are **local programmable** setups (`fcrs` samples eagerly at `init`). `GlobalSetup.lean` adds call-bounded static shared `GlobalSetup` (`GEmulates`, `GRealizes`, `gCompose`) with **non-interposition**: `Z` calls `G` directly without `A`/`S` intercepting, while mutability of `G`'s state through `S`'s own queries depends on `G`'s API. | Computational PPT global setup and dynamic-`SID` GUC stay open. |
| Functionality deltas | Push delivery, witness-extracting $\mathcal{F}_{\mathrm{zk}}$, silent withheld delivery in [Boneh and Shoup][bs23], Section 23.5.3. | `fzkMembership` checks classical `∃ w, R w x`; `fot`/`fsfe` add explicit `abort`/`.aborted`; `fpke`/`fae` use first-write-wins `insertTableIfAbsent` and poll-time lookup; `fsig` adds pull guards `SigState.acceptsSig`/`acceptsKey`; `fsmt` uses `arm`/`live` gating; `fauth`/`fauthDuplex`/`fsmt` are single-message. | Witness-extracting $\mathcal{F}_{\mathrm{zk}}$ and multi-message streaming channels stay open. |

## Check merged constructions (snapshot at `15858184`, 10 December 2026)

This inventory is a **dated snapshot** of `CslibFrontier/Crypto/Protocols/UC/` at commit
`1585818467` (10 December 2026) for reader orientation. Later merges do not update it; inspect the
Lean source, docstrings, and `scripts/check_hardness_assumptions.py --list` for current state.

### Ideal functionalities (snapshot)

| Functionality | File | Parties | Key pull-model interface and notes |
|---|---|---|---|
| `fauth`, `fsmt` | [Channel.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean) | 2 | Single message in `dom κ` (`0 → 1`). `fauth` has `AuthBackdoor` (`leak`, `release`). `fsmt` has `SmtBackdoor` (`status`, `arm`, `deliver`) returning only `SmtStatus` (`submitted`, `live`, `receiverActive`) and never leaking message content. |
| `fauthDuplex` | [DuplexChannel.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean) | 2 | Two-direction single-message authenticated channel (`slot0`, `slot1`) with `DuplexBackdoor` (`leak i`, `release i`). |
| `fke`, `fkeGroup` | [KeyExchange.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchange.lean), [DHKeyExchange/Defs.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean) | 2 | `fke` draws from `keyGen κ` (`C` empty) or `setKey` (`C` nonempty), gated by `deliver i`. `fkeGroup` samples `d ← gen κ` and draws exact `uniformKey F d` only when `C` is empty (letting the adversary supply the key via `setKey` when `C` is nonempty), exposing `d` via `KeGroupInput.params` and `KeGroupStatus.desc`. |
| `fcomVal`, `fcom` | [Commitment.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean) | 2 | Value (`fcomVal`) and bit (`fcom`) commitment after [Canetti and Fischlin][cf01], Figure 2, with `deliverCommit`, `deliverOpen`, and `query`. |
| `fcoin` | [CoinTossing.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/CoinTossing.lean) | 2 | Single-bit coin tossing with selective `deliver0`/`deliver1` and explicit `abort0`/`abort1`; `coin` leaks when `0 ∈ C` or after `deliver0`. |
| `fcrs` | [CRS.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean) | `n` | Local single-session CRS sampling eagerly at `init`; `fcrs_isPPT` and `fcrs_repliesFitOn` are sampler-conditional. |
| `fro`, `froDyadic` | [RandomOracle.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean) | `n` | Local programmable random oracle with lazy cache; `froDyadic` draws in one `ProbComp.unifFin` call (`IsBounded 1`). |
| `fsig` | [Signature.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean) | 2 | Ideal signature after [Canetti][canetti04], Section 2.2 (August 15, 2004 revision), with pull guards `SigState.acceptsSig` and `SigState.acceptsKey`. |
| `fpke`, `fpkeWord` | [PKE.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/PKE.lean) | 2 | Plain unauthenticated PKE with single pending slots, `insertTableIfAbsent`, poll-time `PKEReady0.decryptTable` lookup, and per-request backdoor delivery. |
| `fae`, `faeFixedLen` | [AuthenticatedEncryption.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/AuthenticatedEncryption.lean) | 2 | Pre-shared-key symmetric AE with single send/receive slots, `insertTableIfAbsent`, poll-time lookup (`C` empty), and key-compromise mode (`C` nonempty); `faeFixedLen` fixes `κ`-bit plaintexts. |
| `fzkMembership` | [ZeroKnowledge.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge.lean) | 2 | Language-membership-only ZK: `ZKBackdoor.corruptProve x` checks `∃ w, R w x` classically (no witness extraction). |
| `fot`, `fsfe`, `otSFE`, `ReceiverAnd.functionality` | [ObliviousTransfer.lean](../../CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean), [SFE.lean](../../CslibFrontier/Crypto/Protocols/UC/SFE.lean), [ReceiverAnd/Protocol.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd/Protocol.lean) | 2 / `n` | 1-out-of-2 OT (`fot`) and deterministic SFE (`fsfe`, with 2-party OT `otSFE` and receiver-only AND `ReceiverAnd.functionality`), adapting [Boneh and Shoup][bs23], Sections 23.5.3 and 23.5.7, with explicit `abort`/`.aborted`. |
| `fanon` | [AnonymousChannel.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean) | `n + 1` | Anonymous request-reply channel between server `0` and `n` clients with client-identity unlinkability theorems and strict-PPT certificate `fanon_isPPT`. |
| `fact` | [AnonymousCreditToken.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken.lean), [Core.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean), [PPT.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/PPT.lean) | `n + 1` | Note-faithful anonymous credit token ledger (`0` issuer, `1..n` clients) with conservation, single-use consumption, spend-view invariance, and `fact_isPPT`. |
| `fbc` | [Broadcast.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean) | `n` | Single-sender ideal broadcast with agreement, validity, and zero-call-budget theorems. |
| `fkem`, `fkemUniform` | [KEM.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean) | 2 | Single-session pull-port KEM (`fkemUniform` draws uniform bit-string keys) with reachable invariants, honest encap/decap agreement, and key uniformity. |
| `fnizk` | [NIZK.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean) | `n + 1` | Concurrent, handle-indexed, prover-anonymous ideal NIZK with ledger invariants, witness extractability on accepted proofs, and strict-PPT certificate `fnizk_isPPT`. |
| `foprf` | [OPRF.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/OPRF.lean) | 2 | Ticket-counted two-party OPRF (`0` server, `1` client) with lazy evaluation table and ticket-conservation invariant (`foprf_ticket_conservation`). |
| `fsyncSig` | [SyncSig.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean) | `n` | Synchronous authenticated-round and ideal-PKI signature-chain hybrid functionality used by `DolevStrong`. |
| `fvss`, `fvssHiding`, `fvssCommitted` | [VSS.lean](../../CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean) | `n` | Single-dealer verifiable secret sharing with deal consistency, agreement, binding, validity, and deal-phase privacy. |
| `indepCoinFunc` | [GlobalSetup.lean](../../CslibFrontier/Crypto/Protocols/UC/GlobalSetup.lean) | 1 | Separation target (revealing its uniform coin on `onBackdoor`) for `localCoinProto_realizes_indepCoinFunc` vs. `not_gRealizes_coinSetup`. |

### Protocol constructions (snapshot)

At `1585818467`, `Constructions/` has 22 directories spanning unrestricted and profile-restricted
`Computational.EmulatesOn` realizations, call-bounded realizations, concrete reductions and
separations, and supporting protocol infrastructure.

| Construction | Headlines | Layer | Profile / scope limits | Assumptions |
|---|---|---|---|---|
| **CoinTossing** (`coinTossProtocol` → `fcoin`) | [CoinTossing.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/CoinTossing.lean) `realizes_coinToss`; [Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/CoinTossing/Certificates.lean) `coinToss_emulatesOn` | Call-bounded + unrestricted `EmulatesOn` (error `0`) | None (`coinTossSource`, `coinTossTarget` unrestricted). | None (local `fcom`-hybrid; selective delivery/abort). |
| **OTPSecureChannel** (`padHybridProtocol P` → `fsmt`) | [Security.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Security.lean) `padProtocol_realizes`, `padProtocol_realizes_compose`, `xorPad_realizes`; [Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Certificates.lean) `pad_emulatesOn_exact`, `xorPad_emulatesOn` | Call-bounded + unrestricted `EmulatesOn` (error `0`) | None on `padSource`/`padTarget`; `PadScheme.keyGen` and protocol PPT are separate. | `PadScheme.secrecy` in the heterogeneous `(fke, fauth)`-hybrid model (`composeHetFamily`); call-bounded `padProtocol_realizes` takes `(P.ctGen κ).IsQueryBounded (p.eval κ)`, `padProtocol_realizes_compose` composes realizations of `fke` and `fauth`, and `pad_emulatesOn_exact` takes `PadScheme.Efficient`. |
| **ReceiverAnd** (`compose inOT fot` → `ReceiverAnd.functionality`) | [ReceiverAnd.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd.lean) `realizes_receiverAnd`; [Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd/Certificates.lean) `ReceiverAnd.strictSimulation` | Call-bounded + strict-PPT simulator composition (no `EmulatesOn`) | Exact equality for any strict-PPT `A`, arbitrary `Z`, and any `WordPort`s. | None (local `fot`-hybrid). |
| **JointStateSignature** (`jucSigProtocol m` → `fsig.multiSession (Fin m)`) | [JointStateSignature.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean) `jucSigProtocol_realizes`, `jucSig_emulates_composeMulti`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean) `jucSig_dummy_witness`, `jucSig_emulatesOn_admissible` | Call-bounded + profile-restricted `EmulatesOn` (error `0`) | Call-bounded holds for all `m : ℕ`; computational `Realize.lean` needs `m ≥ 1` (`[NeZero m]`). `jucSigSource` requires `JucSigAdversaryAdmissible` on `A` while `tester` admits all strict-PPT `Z` for every admissible `A`. | None (ideal shared `fsig`). |
| **ROCommitment** (`roCommitProtocol` → `fcom`) | [ROCommitment.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/ROCommitment.lean) `realizes_roCommit`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/ROCommitment/Realize.lean) `roCommit_dummy_witness`, `roCommit_emulatesOn_admissible` | Call-bounded + profile-restricted `EmulatesOn` | `roCommitSource` requires `SteadyAdversaryAdmissible` + `AdversaryCap`; `roCommitSource_tests_dummy` admits all strict-PPT `Z` for `dummyAdversary`. | Local programmable `froDyadic`, authenticated `0 → 1` channel, eventual `κ ≤ saltBits κ` and `κ ≤ outBits κ` (separate from `ROCommitParamsEfficient`, whose `saltBits_poly`/`outBits_poly` fields require unary polytime length schedules for computational witnesses only). |
| **DHKeyExchange** (`dhReal F gen` → `fkeGroup F gen`) | [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Realize.lean) `dhDummyWitness_of_ddh`, `dh_emulatesOn_admissible_of_ddh` | Profile-restricted `EmulatesOn` | `dhSource` requires `DhAdversaryAdmissible` + `AdversaryCap`; `dhDummyWitness_of_ddh` + `dhSource_tests_dummy` admit all strict-PPT `Z` and samplers for `dummyAdversary`. | `PrimeOrderGroupFamily.DDH` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#group-based-assumptions)) + `fauthDuplex`. |
| **UCSignature** (`sigProtocol S` realizes `fsig`, with EUF-CMA necessity) | [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean) `sig_emulatesOn`, `sig_dummy_witness`; [Converse.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Converse.lean) `eufCma_of_emulatesOn` | Profile-restricted `EmulatesOn` (`EUFCMA → EmulatesOn` and `EmulatesOn → EUFCMA`) | `sigSource` (`Profile.execCut`) restricts `Z` via `AdversaryCap` + `Computational.ProtocolCap`. Corrupted signer `0 ∈ C` does not learn `sk` or pick `pk`. | `WordSignatureScheme.EUFCMA` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#authentication-and-signatures)); stateless signing and perfect completeness bundled. |
| **SigmaZK** (`sigmaZKProtocol cfg` → `fzkMembership cfg.rel`) | [SigmaZK.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean) `realizesWithin_sigmaZK`, `realizes_sigmaZK`, `realizes_sigmaZK_listRepetition`, `eval_exec_sigmaZKHonestEnv` | Call-bounded statistical only | Language membership `fzkMembership`; completeness proved separately under `sigmaZKHonestEnv`. | `SigmaZKSecurity` (statistical HVZK `δ`, 2-special soundness, atom bound `α`) in local `fcomVal`-hybrid. |
| **CRSCommitment** (`crsCommitProtocol` → `fcom`) | [Security.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Security.lean) `advantage_crsCommit_honestCommitter_le`, `advantage_crsCommit_dummy_le`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Realize.lean) `isPPT_fixedCRSRun`, `crsCommitDummyWitness_of_ddh`, `crsCommitWitness_of_ddh`, `crsCommit_emulatesOn_admissible_of_ddh` | Profile-restricted `EmulatesOn` + concrete advantage reductions | `crsCommitSource` admits every strict-PPT `A` and requires `AdversaryCap` on `Z`; `crsCommitDummyWitness_of_ddh` + `crsCommitSource_tests_dummy` admit all strict-PPT `Z` and samplers for `dummyAdversary`. Concrete bounds: `0` (`C = {0, 1}`), `q⁻¹ + 1 / 2 ^ κ` (`C = {0}`), `DDHAdv + 7 / 2 ^ κ` (`0 ∉ C`). | `PrimeOrderGroupFamily.DDH` for polytime deterministic setup `fun n => PMF.pure (d n)` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#group-based-assumptions)), local `fcrs`, authenticated `0 → 1` channel, `sampleExp`. |
| **UCObliviousTransfer** (`pvwOTProtocol` → `fot Bool`) | [UCObliviousTransfer.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer.lean) `eval_exec_pvwOT_honest_complete`, `eval_exec_pvwOT_abort_complete`, `advantage_pvwOT_dummy_sampled_le`; [Concrete.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Concrete.lean) `pvwOT_corruptSender_indistinguishableWithin`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean) `isPPT_pvwDDHDistinguisherSampled`, `pvwOTDummyWitness_of_ddh`, `pvwOTWitness_of_ddh`, `pvwOT_emulatesOn_admissible_of_ddh` | Profile-restricted `EmulatesOn` + concrete advantage reductions | `pvwOTSource` admits every strict-PPT `A` and requires `AdversaryCap` on `Z`; `pvwOTDummyWitness_of_ddh` + `pvwOTSource_tests_dummy` admit all strict-PPT `Z` and samplers for `dummyAdversary`. Concrete bounds: `0` (`C = {0, 1}`), `6 / 2 ^ κ` (`C = {0}`), `DDHAdv + q⁻¹ + 25 / 2 ^ κ` (`0 ∉ C`). | `PrimeOrderGroupFamily.DDH` for polytime deterministic setup `fun n => PMF.pure (d n)` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#group-based-assumptions)) over `DecodablePrimeOrderGroupFamily`, local `fcrs`, authenticated channels, explicit abort, `sampleExp`. |
| **UCPKE** (`pkeProtocol E` → `fpke` / `fpkeWord`) | [Defs.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCPKE/Defs.lean) `eval_exec_pkeProtocol_of_mem`; [Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCPKE/Certificates.lean) `pkeProtocol_isPPT`, `fpke_isPPT`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCPKE/Realize.lean) `witness_pkeProtocol`, `witness_pkeProtocol_wordINDCCA2`, `witness_cramerShoup`, `emulatesOn_pkeProtocol_admissibleTesters`, `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`, `emulatesOn_cramerShoup_admissibleTesters`, `boundedEmulation_pkeProtocol_of_outputBounded`, `boundedEmulation_cramerShoup` | Profile-restricted `EmulatesOn` + `BoundedEmulation` (`OutputBounded`) | `pkeSourceProfile` admits every strict-PPT `A`, all strict-PPT `Z` (`0 ∈ C`), and requires simulator-independent source-side `ExecCap` (`AdversaryCap` + `ProtocolCap` on `pkeProtocol E`) when `0 ∉ C`. Generic `emulatesOn_*` targets uncapped `pkeTargetProfile` (`#10521`, not excluding self-echo simulators on `C = {1}`/`{0}` or supplying `Witness.isPPT_ideal_exec`), while `boundedEmulation_*` targets matched `Profile.execCut` profiles (`pkeSourceProfile_tests_dummy_cramerShoup` admits all strict-PPT `Z` with `dummyAdversary`). Sealed-coin black-box port corruption applies for both `0 ∈ C` (`sk`/coins sealed, honest `pk`) and `C = {1}` (encryption coins sealed; `fpke` masks/records under registered `pk`). | `WordPKEScheme.Correct`, `WordPKEScheme.IsPPT`, `WordPKEScheme.LeakagePPT`, `WordPKEScheme.OutputBounded` (for `BoundedEmulation`), and `Encryption.INDCCA2On` (`Encryption.WordINDCCA2` for `fpkeWord`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#encryption); DDH + collision-resistant hash for multiplicative Cramer-Shoup). |
| **UCSymmetricAE** (`aeProtocol E` → `faeFixedLen`) | [ProtocolPPT.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE/ProtocolPPT.lean) `fae_isPPT`, `aeProtocol_isPPT`; [UCSymmetricAE.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE.lean) `eval_exec_aeProtocol_of_nonempty`, `advantage_uc_ae_eq_realIdealAE`, `witness_aeProtocol`, `emulatesOn_aeProtocol`, `emulatesOn_prfEncryptThenMAC` | Profile-restricted `EmulatesOn` (tight `1:1` honest reduction; `0` error for nonempty `C`) | `aeSourceProfile` admits every strict-PPT `A`, all strict-PPT `Z` (`C.Nonempty`), and requires `AdversaryCap` (`C = ∅`). Single-session, `κ`-bit plaintexts, pre-shared key exposed on nonempty `C`. | `SymmetricCipher.RealIdealAE` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#encryption)); PRF for `prfEncryptThenMAC`. |
| **DolevStrong** (`dsProtocol n sender t M` → `fbc n sender M`) | [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean) `realizesWithin_dolevStrong`, `realizes_dolevStrong`; [Concrete.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Concrete.lean) `ds_indistinguishableWithin` | Call-bounded statistical (`0` error) + concrete bounds | Synchronous `t + 1`-round broadcast with `C.card ≤ t` (or `C = univ`); no `EmulatesOn`. | Ideal `fsyncSig` PKI/round hybrid. |
| **HelperOT** (`helperOTProtocol M` → `HelperOT.fot M`) | [HelperOT.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT.lean) `realizes_helperOT_of_helperHonest`, `helperOT_not_realizes_corruptHelper`, `not_realizes_helperOT`; [Concrete.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean) | Call-bounded statistical (`0` error when `2 ∉ C`) + corrupt-helper impossibility | 3-party helper-assisted OT; exact realization for honest helper (`2 ∉ C`), impossibility (`advantage ≥ 1 / 2`) for `C = {2}`. | None (honest helper `2 ∉ C`). |
| **GMW2PC** (`gmwFotProtocol` in `fot`-hybrid) | [Protocol.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Protocol.lean); [ActiveSeparation.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/ActiveSeparation.lean) `advantage_gmwFot_andCircuit_eq_one`, `not_realizes_gmwFot_andCircuit` | Active-corruption separation (exact advantage `1` on AND circuit) | Composes `gmwHybrid` with `fot Bool` via `composeMulti`; proves failure to UC-realize `fsfe` against malicious `C = {0}`. | Multi-session `fot Bool` hybrid. |
| **UCAdaptiveOTPChannel** (`bhOTPChannel` vs. `fsmtGroupAdaptive`) | [ErasingDDH.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAdaptiveOTPChannel/ErasingDDH.lean) `advantage_bhReal_bhMid_true_le_ddh`; [Separation.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAdaptiveOTPChannel/Separation.lean) `advantage_bhOTP_withWriteOnce_ge_one_sub_inv`; [Concrete.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAdaptiveOTPChannel/Concrete.lean) | Concrete adaptive DDH hybrid hop + write-once non-erasing separation | Adaptive Beaver–Haber DH-OTP channel; proves zero-slack DDH hop under erasures and `≥ 1 - q⁻¹` non-erasing separation; full adaptive `EmulatesOn` open. | Concrete DDH game; `Adaptive.lean` / `AdaptiveStorage.lean`. |
| **UCJointStateCRS** (`jucCRSProtocol F d m` → `fcom.multiSession (Fin m)`) | [Protocol.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Protocol.lean) `jucCRSProtocol_isBounded`; [Simulation.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Simulation.lean) `eval_exec_jucCRS_corruptBoth`, `advantage_jucCRS_corruptCommitter_le`; [Security.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Security.lean) `advantage_jucCRS_honestCommitter_le`, `advantage_jucCRS_dummy_le`; [Realize.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Realize.lean) `isPPT_jucFixedCRSRun`, `jucCRSDummyWitness_of_ddh`, `jucCRSWitness_of_ddh`, `jucCRS_emulatesOn_admissible_of_ddh` | Profile-restricted `EmulatesOn` + concrete advantage reductions | Multiplexes `m` commitments over one shared `fcrs` (single committer `0`, single receiver `1`, one static `C`; `Realize.lean` needs `[NeZero m]`); `jucCRSSource` admits every strict-PPT `A` and requires `AdversaryCap` on `Z`; `jucCRSDummyWitness_of_ddh` + `jucCRSSource_tests_dummy` admit all strict-PPT `Z` and samplers for `dummyAdversary`. Concrete bounds: `0` (`C = {0, 1}`), `q⁻¹ + 1 / 2 ^ κ` (`C = {0}`), `DDHAdv + (2 * m + 5) / 2 ^ κ` (`0 ∉ C`). | `PrimeOrderGroupFamily.DDH` for polytime deterministic setup `fun n => PMF.pure (d n)` (`standard`, [assumptions.md](../programs-crypto-and-probability/assumptions.md#group-based-assumptions)), local shared `fcrs`, authenticated `0 → 1` channel, `sampleExp`. |
| **UCOPRF** (`oprfReal` → `foprf`) | [RealUnified.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/RealUnified.lean) `eval_exec_oprf_of_serverCorrupt`, `advantage_oprf_le_bad`; [Concrete.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Concrete.lean) `oprf_serverCorrupt_indistinguishableWithin`, `oprf_preDeliver_dummy_indistinguishableWithin` | Concrete until-bad / corrupt-server / pre-deliver bounds (no `EmulatesOn`) | Exact equality when server `0 ∈ C`; honest-server bad-event reduction under `oprfRO`; full OMDH/`EmulatesOn` open. | Local programmable `oprfRO`, `DecodablePrimeOrderGroupFamily`. |
| **AnonymousCreditToken** (`voleACTProtocol` over `fanon` + `fnizk`) | [Protocol.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean) `voleACTProtocol_polyBounded`; [Completeness.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Completeness.lean) `eval_exec_voleACT_honestIssueSpend`; [Invariant.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Invariant.lean) | Protocol machine, call budgets, invariants, and honest completeness (realization open) | `(n + 1)`-party VOLE-ACT over embedded `fanon` and composed `fnizk`; UC realization of `fact` open. | Embedded `fanon`, composed `fnizk`. |
| **UCAuthChannel** (`authChannelProtocol` over `fsig` → `fauth`) | [Defs.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean), [Handlers.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Handlers.lean) `authRealMachine_honest_complete`, [Ports.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean) | Partial execution-machine and port-codec infrastructure | Single-activation handler equations, honest completeness, and `WordPort` codecs; realization proof open. | Ideal `fsig` hybrid. |
| **UCGlobalSetup** (`gRO`) | [GlobalRO.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCGlobalSetup/GlobalRO.lean) `gRO`, `gRO_isBounded` | Shared global-setup building block (`GlobalSetup`) | Non-programmable read-only global random oracle with lazy `memoize` cache; protocol realization open. | Shared non-programmable `GlobalSetup`. |
| **UCVSS** (`vssProtocol` over `fvssNet` → `fvss`) | [Protocol.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean) `fvssNet_polyBounded`, `vssHybrid_polyBounded`, `vssProtocol_polyBounded` | Protocol machine and call budgets (realization open) | `n`-party Feldman VSS over `(fsmt, fbc)` hybrid `fvssNet`; simulation and realization of `fvss` open. | `(fsmt, fbc)` hybrid network `fvssNet`. |

### Impossibility, separation, and boundary witnesses (snapshot)

- **Plain-model commitment impossibility** ([Impossibility/Commitment.lean](../../CslibFrontier/Crypto/Protocols/UC/Impossibility/Commitment.lean)):
  for any one-commit/one-open `PlainCommitmentScheme` with polynomial-call-bounded `verify`,
  concrete single-`κ` bounds `not_emulatesDummyWithin_fcom` and `not_realizesWithin_fcom` hold when
  `scheme.acceptProb κ false + scheme.acceptProb κ true` exceeds `1` plus the concrete error terms
  at `κ`, while asymptotic `not_realizes_fcom` rules out `Realizes` when that sum is eventually at
  least `1 + c` for some `c > 0` (adapting [Canetti and Fischlin][cf01], Theorem 6).
- **Plain-model OT impossibility** ([ObliviousTransfer.lean](../../CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean)):
  for any one-message `PlainSenderOT` with polynomial-call-bounded `recv`, concrete single-`κ`
  `not_realizesWithin_fot_of_plainSenderOT` rules out `RealizesWithin` against `fot Bool` when
  `scheme.acceptProb κ false + scheme.acceptProb κ true` exceeds `3 / 2 + ε 1 (2 * pR + 4) κ`, and
  asymptotic `not_realizes_fot_of_plainSenderOT` rules out `Realizes` against `fot Bool` when that
  sum is eventually at least `3 / 2 + c` for some `c > 0`.
- **Local vs. global setup separation** ([GlobalSetup.lean](../../CslibFrontier/Crypto/Protocols/UC/GlobalSetup.lean)):
  `localCoinProto_realizesWithin_indepCoinFunc` (explicit `0`-error realization in the local public
  1-bit CRS hybrid model `localCoinCRS`, via the programming simulator `localCoinSim` reading
  `indepCoinFunc.onBackdoor`, with asymptotic corollary `localCoinProto_realizes_indepCoinFunc`)
  contrasts with `gAdvantage_coinSetup_eq_half` (exact advantage `= 1 / 2` under shared
  `coinSetup`, yielding `not_gRealizesWithin_coinSetup` and `not_gRealizes_coinSetup`).
- **Adaptive erasing vs. non-erasing separation** ([UCAdaptiveDummy.lean](../../CslibFrontierTests/Crypto/UCAdaptiveDummy.lean),
  [UCAdaptiveSeparation.lean](../../CslibFrontierTests/Crypto/UCAdaptiveSeparation.lean)):
  `erasing_adaptiveEmulates` proves emulation with erasures, while `not_adaptiveEmulates_nonErasing`
  and `not_adaptiveEmulatesWithin_nonErasing_witness` prove emulation fails when past snapshots are
  exposed.
- **Reply-bound boundaries:** `not_isReplyBounded_padSimWith`
  ([OTPSecureChannel/Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Certificates.lean))
  proves universal-state `Machine.IsReplyBounded` fails for unsanitized `padSimWith` on
  off-invariant states (the sanitized `padSimClean` satisfies it for `pad_emulatesOn_exact`);
  [UCPPTLink.lean](../../CslibFrontierTests/Crypto/UCPPTLink.lean) exhibits a strict-PPT lifted
  adversary whose linked environment fails `Environment.IsPPT` without a reply cap.

## Audit authenticated global ports

For deployments using `GlobalSetup/Authenticated.lean`, check the following additional
assumptions before applying `AuthEmulatesWithin.compose`.

- Only the binding layer connects to the raw `Stamped` setup. Check each component's
  reservation in both worlds. A machine can select any position in its own reservation.
  Use `atPosition` for a fixed origin or verify the handler's choice separately.
- Check `owner` against the static party assignment. For corruption set `C`, `routeAccess`
  gives both the adversary and simulator `access` to their own origin and positions
  delegated to parties in `C`. An unowned position is never delegated. Check forwarded
  requests separately, since a caller may induce the component to act on its behalf.
- The replacement context has the larger `outside` view, including every unreserved
  position. Establish disjoint reservations for the lifetime of the same setup. When
  using `SessionPath`, check that concrete encodings preserve the required separation.

## Map a real deployment to the model

Before relying on a UC theorem for an implemented protocol, verify these seven boundaries:

1. **Scheduling and liveness.** In `Execution.lean`, `Z` drives every activation while the adversary
   mediates delivery; slot rules (`PKEState.pending0`/`pending1`/`ready0`/`ready1`,
   `AEState.pending0`/`ready1`, `SmtState.armed`) belong to specific functionalities. Neither
   `Realizes` nor `EmulatesOn` implies liveness without a completeness witness.
2. **Authentic channels and local setups.** Constructions over `fauth`, `fauthDuplex`, `fcrs`, or
   `fro`/`froDyadic` assume tamper-free authentication and single-session local setup; reusing a CRS
   or random oracle across sessions leaves that model.
3. **Static corruptions and secret exposure.** No merged construction at `1585818467` proves
   adaptive, global-setup, or push-model `Computational.EmulatesOn` (though `UCAdaptiveOTPChannel`
   adds concrete adaptive DDH-hop and write-once separation bounds, `UCGlobalSetup` adds `gRO`, and
   `TypedPush` bridges call-bounded pull emulation to typed push). Check whether `π κ C` matches
   your compromise model (e.g., `sigProtocol` and `pkeProtocol` withhold `sk` and key-generation
   coins and keep honest `pk` generation even when `0 ∈ C`, `pkeProtocol` likewise withholds party
   `1`'s encryption coins when `C = {1}`, while `aeProtocol` exposes the shared
   key on nonempty `C`) and that honest parties share no out-of-band state.
4. **Randomness and approximate sampling.** Distinguish fair-coin approximate samplers
   (`PrimeOrderGroupFamily.sampleExp`, using `ProbComp.sampleModNat` modular reduction of
   `κ + |encNat q|` fair coins for statistical distance `≤ 1 / 2 ^ κ`) from exact draws
   (`ProbComp.uniform` in `fkeGroup`; `pvwUnifExp` via `ProbComp.unifFin (q - 1)` in
   `pvwOTProtocolIdeal`, whereas `pvwOTProtocol` uses `sampleExp`). Full adaptive-erasure UC realizations are not proved for any merged
   construction (`UCAdaptiveOTPChannel` proves a concrete DDH hybrid hop and a write-once
   non-erasing separation).
5. **Port decoders vs. wire validation and reply caps.** `WordPort` decoders are the PPT accounting
   interface at typed ports; protocol wire checks live in explicit predicates (`dom`, `validMsg`,
   `DecodablePrimeOrderGroupFamily.isElem`). Check each protocol's exact behavior—for instance,
   `pvwOTProtocol`'s (and `pvwOTProtocolIdeal`'s) honest receiver applies total word decryption without validating sender
   ciphertexts. Where a `Profile` imposes `AdversaryCap`, `Computational.ProtocolCap`, or
   `Computational.ExecCap`, those
   predicates do not fix a preset bound: `Computational.ReplyCap` existentially quantifies over a
   unary-output polynomial-time `cap : EnvParam → ℕ` (`ComputableInPolyTime cap encEnvParam
   encUnary`, i.e., a polynomially bounded value) on reachable encoded replies. `AdversaryCap`
   applies `ReplyCap` to `liftAdversary (A k set)` across the whole `execSpec` (`party`
   pass-through and adversary `control`), quantified universally over all external stateful function
   oracles on `WordInterface.exec party net`. `Computational.ProtocolCap` applies to
   `absorbAdversary C A Z` and caps routed protocol replies (such as real `sigProtocol` replies
   under `sigSource` or real `pkeProtocol` replies under `pkeSourceProfile` when `0 ∉ C`), while
   `Computational.ExecCap` (used by `Profile.execCut` and `BoundedEmulation`) conjoins
   `AdversaryCap` and `ProtocolCap`.
6. **Session isolation and arity.** Check whether the theorem covers one session (`Composition.lean`,
   `Computational.lean`), fixed `Fin m` (`MultiSession.lean`, `JointStateSignature`), or depth-1
   dynamic `SID`s (`DynamicMultiSession.lean`). Multiplexing sessions over one key requires explicit
   session-tag domain separation.
7. **Hardness assumptions and attacker class.** Computational UC theorems assume uniform classical
   strict-PPT participants and samplers; check [assumptions.md](../programs-crypto-and-probability/assumptions.md)
   for setup-law efficiency and domain restrictions.

## Verify axioms and assumptions locally

**Prerequisites:** a configured checkout with Lean and Lake installed ([Get oriented and build](getting-started.md)).

1. **Build the target module and its test client:**

```bash
scripts/build.sh --wfail --iofail CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize CslibFrontierTests.Crypto.UCDHKeyExchangePPT
```

**Expected result:** exit status `0` with no warnings. On missing cache artifacts, restore the build
cache via [Get oriented and build](getting-started.md) and retry.

2. **Run the incremental axiom audit on the target module** (substitute your module name):

```bash
lake exe check_axioms --module CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize
```

**Expected result:** exit status `0`, confirming every exported and private declaration in the
module (and its `CslibFrontier` dependencies) depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom axioms:

```text
Axiom audit passed (incremental, 1 requested): ...
```

Do not check in `#guard_msgs in #print axioms` tests asserting the standard three axioms—CI runs
`lake exe check_axioms` across the entire library. Add `#print axioms` guards only for results
intentionally restricted to a strict subset (such as choice-free theorems).

3. **List registered hardness assumptions and their dependent theorems:**

```bash
scripts/build.sh --wfail --iofail CslibFrontier
python3 scripts/check_hardness_assumptions.py --list
```

**Expected result:** prints every assumption from
[assumptions.md](../programs-crypto-and-probability/assumptions.md) with its dependent theorems.
The checker refuses stale build outputs and exits nonzero unless `lake build CslibFrontier` is
current at the checked-out revision (pass `--no-build-check` only when inspecting an already-built
tree).

[canetti04]: ../sources.md#canetti04
[canetti20]: ../sources.md#canetti20
[canettirabin03]: ../sources.md#canettirabin03
[cdpw07]: ../sources.md#cdpw07
[cf01]: ../sources.md#cf01
[bs23]: ../sources.md#bs23
