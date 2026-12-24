/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.RingElection.Anonymous.Waves
public import CslibFrontier.Computability.Distributed.RingElection.Anonymous.Impossibility

/-!
# Rotational Symmetry Steps on Anonymous Rings

Umbrella module re-exporting synchronous-round and sequential-FIFO-wave rotational symmetry steps
on anonymous oriented rings `Fin n` (steps towards [Angluin][Angluin1980b], not the general
processor-network covering impossibility endpoints of `[Angluin1980b]`):

* `CslibFrontier.Computability.Distributed.RingElection.Anonymous.Waves`: asynchronous FIFO
  anonymous ring protocols, cyclic shift equivariance (`AnonAsyncProtocol.exec_shift_eq`),
  sequential FIFO waves (`AnonAsyncProtocol.mtr_clockwiseWave_uniform`,
  `AnonAsyncProtocol.mtr_counterWave_uniform`), and non-interference of distinct delivery events
  (`AnonAsyncProtocol.enabled_step_of_ne`).
* `CslibFrontier.Computability.Distributed.RingElection.Anonymous.Impossibility`: synchronous
  anonymous ring protocols (`AnonProtocol`) and synchronous/asynchronous symmetry impossibility
  steps (`AnonProtocol.not_electsUniqueLeader_sync_of_two_le`,
  `AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`,
  `AnonAsyncProtocol.exists_fair_maximal_rotWave_run`,
  `AnonAsyncProtocol.not_electsUniqueLeaderFair_of_two_le`).

## Main definitions

* `Cslib.Distributed.RingElection.AnonProtocol`, `AnonProtocol.unidir`,
  `AnonProtocol.stateFrom`, `AnonProtocol.run`, `AnonProtocol.leaders`,
  `AnonProtocol.ElectsUniqueLeader`.
* `Cslib.Distributed.RingElection.RingDir`, `AnonAsyncOut`, `AnonAsyncProtocol`,
  `AnonAsyncProtocol.unidir`, `AnonAsyncConfig`, `AnonEvent`, `AnonAsyncProtocol.lts`.
* `Cslib.Distributed.RingElection.clockwiseWave`, `counterWave`, `rotSchedule`.
* `Cslib.Distributed.RingElection.AnonAsyncProtocol.IsFairExecution`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.ElectsUniqueLeaderFair`.

## Main results

* `Cslib.Distributed.RingElection.AnonProtocol.stateFrom_shift_eq`,
  `Cslib.Distributed.RingElection.AnonProtocol.state_shift_eq`,
  `Cslib.Distributed.RingElection.AnonProtocol.leaders_card_eq_zero_or_self`,
  `Cslib.Distributed.RingElection.AnonProtocol.not_electsUniqueLeader_sync_of_two_le`.
* `Cslib.Distributed.RingElection.AnonAsyncProtocol.exec_shift_eq`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.enabled_step_of_ne`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.mtr_clockwiseWave_uniform`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.mtr_counterWave_uniform`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.exists_fair_maximal_rotWave_run`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.not_electsUniqueLeaderFair_of_two_le`.

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
-/
