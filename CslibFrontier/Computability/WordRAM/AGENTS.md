# Word-RAM Guide (`CslibFrontier/Computability/WordRAM/`)

Supplement to [AGENTS.md](../../../AGENTS.md), [policy/taste.md](../../../policy/taste.md), and
[choosing-models.md](../../../manual/workflows/choosing-models.md). See also
[Algorithms/WordRAM/AGENTS.md](../../Algorithms/WordRAM/AGENTS.md) and
[DataStructure/AGENTS.md](../../DataStructure/AGENTS.md).

## Canonical Spine

| Layer | Modules | Key APIs |
|---|---|---|
| Machine & basis | [Basis](Basis.lean), [Defs](Defs.lean), [MapOp](MapOp.lean), [Width](Width.lean) | `Basis`, `Basis.standard`, `Basis.Simulates`, `exactStandard`, `Fits`, `Op`, `Cond` |
| Structured IR | [Structured](Structured.lean), [Notation](Notation.lean), [Compile](Compile.lean), [Turing](Turing.lean) | `Code`, `Exec`, `ReadsWidth`, `IsRandFree`, `ram[...]`, `Code.assemble`, `WordBounded` |
| Nat arithmetic | [NatLog](NatLog.lean), [NatClog](NatClog.lean), [NatSqrt](NatSqrt.lean), [NatGcd](NatGcd.lean), [NatNthRoot](NatNthRoot.lean) | `Nat.{log,clog,sqrt,gcd,nthRoot}` |
| Symbolic exec | [SymbolicExec](SymbolicExec.lean), [Call](SymbolicExec/Call.lean), [CanonicalCall](SymbolicExec/CanonicalCall.lean), [GhostLoop](GhostLoop.lean), [RegisterFrame](RegisterFrame.lean) | `WP`, `wram_exec`, `wram_simp`, `wram_bounded`, `WP.of_spec`, `WP.of_spec_rename`, `ExecWithin.loop_invariant_state` |
| Heap & `Memory.Prog` | [Allocation](Allocation.lean), [Heap](Heap.lean), [Realization/Basic](Realization/Basic.lean), [BackendFrame](Realization/BackendFrame.lean), [ForRangeFold](Realization/ForRangeFold.lean), [FramedLoop](Realization/FramedLoop.lean), [BoundedTactic](Realization/BoundedTactic.lean) | `Block`, `Owns`, `HeapAssertion`, `Modifies`, `Realizes`, `RealizesBounded`, `forRangeFoldProg`, `realize`, `realize_using` |
| Recursion & random | [Procedure/{Notation,Eval,Compile}](Procedure/Compile.lean), [Randomized/Defs](Randomized/Defs.lean), [Realization/Random](Realization/Random.lean) | `proc[...]`, `Body.Eval`, `Body.Eval.execWithin`, `RandCfg`, `stepRand`, `RealizesRand` |
| Peer models | [PointerMachine/{Defs,Simulation}](PointerMachine/Simulation.lean), [OfTuring](OfTuring.lean), [Turing/Overhead](Turing/Overhead.lean) | `PointerMachine.model`, Word-RAM ↔ Turing and PointerMachine simulations |

## Authoring Rules & Tactics

- **Prefer `Memory.Prog` + `Realizes` / `RealizesBounded` / `RealizesRand`:** Author new
  programs over `DataStructure/Memory/` and certify with `realize`
  ([Realize](../../Tactic/Realize.lean), [BoundedTactic](Realization/BoundedTactic.lean),
  [RealizeRand](../../Tactic/RealizeRand.lean)). Reserve raw `Code B r` with manual `Fin r`
  registers for compiler/simulation internals or single-leaf bit-parallel kernels.
- **No parallel machine forks:** [CostedIR/WordRAM/Realize](../CostedIR/WordRAM/Realize.lean) is
  scoped to `CostedIR` compilation; ordinary Word-RAM code uses `Memory.Prog` + `Realization`.
  Avoid new [MemoryWindow](MemoryWindow.lean) clients when a runtime base parameter suffices, and
  do not add unbridged Word-RAM variants without a zero-overhead bridge to `Cslib.WordRAM`.
- **Tactics:** Reuse `fits` ([Fits](../../Tactic/Fits.lean)), `wram_omega`
  ([WramOmega](../../Tactic/WramOmega.lean)), `stride_omega`
  ([StrideOmega](../../Tactic/StrideOmega.lean)), `update_simp`
  ([UpdateSimp](../../Tactic/UpdateSimp.lean)), and `wram_exec`. Never put `[simp]` on step
  functions.

## High-Fan-In Hubs

High-fan-in hubs include [Basis](Basis.lean), [Defs](Defs.lean), [Structured](Structured.lean),
[Notation/Init](Notation/Init.lean), [Notation](Notation.lean), [Allocation](Allocation.lean),
[Time](Time.lean), [Compile](Compile.lean), [Heap](Heap.lean),
[RegisterFrame](RegisterFrame.lean), [MapOp](MapOp.lean), [Trace](Trace.lean),
[Dynamic](Dynamic.lean), [Subroutine](Subroutine.lean), [ListArray](ListArray.lean),
[GhostLoop](GhostLoop.lean), and [SymbolicExec](SymbolicExec.lean) (check live fan-out with
[check_hub_impact.py](../../../scripts/check_hub_impact.py)). Put new lemmas in leaves and demote
proof-only `public import`s to plain `import`.
