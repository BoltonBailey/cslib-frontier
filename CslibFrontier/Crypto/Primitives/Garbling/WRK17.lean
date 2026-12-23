/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.WRK17.AuthBit
public import CslibFrontier.Crypto.Primitives.Garbling.WRK17.Protocol
public import CslibFrontier.Crypto.Primitives.Garbling.WRK17.Soundness

/-!
# WRK '17 Authenticated Garbling

The information-theoretic authenticated garbling layer of Wang, Ranellucci, and Katz
[WangRanellucciKatz2017], combining TinyOT-style two-party IT-MAC authenticated bits
[NielsenNordholtOrlandiBurra2012] with Free-XOR garbling [KolesnikovSchneider2008] over
`Cslib.Circuits.Circuit HalfGates.signature n m` and any characteristic-`2` ring `F`.

## Scope and simplifications

* This development formalizes the **information-theoretic online authenticated-garbling layer**:
  authenticated bits (`AuthBit`) and their linear algebra (`WRK17.AuthBit`), authenticated
  preprocessing (`Preproc`, `Preproc.Valid`, `Preproc.mkHonest`), garbling and evaluation with
  abort (`garble`, `eval` in `WRK17.Protocol`), honest evaluation correctness (`eval_correct`),
  and online output soundness (correctness-with-abort) `≤ 1 / |F|` independent of circuit size
  and output count (`eval_rekeyB_maliciousGarbler_sound_le` in `WRK17.Soundness`).
* Preprocessing validity (`Preproc.Valid`), independence of the malicious garbler's message
  `(G, inLabels)` from Evaluator `B`'s uniform global key `ΔB` (modeled via `Preproc.rekeyB`),
  and single-message all-Evaluator input `x : Fin n → Bool` are assumed as preconditions. The
  interactive preprocessing protocol (`Π_Pre` / leaky AND distillation), two-party Garbler-input
  opening, selective-failure / input-privacy resistance against a malicious garbler, computational
  evaluator privacy under circular correlation robustness of `H`, and full UC simulation are not
  formalized here (tracked in #13384, #5293).

## Main definitions

* `Cslib.Crypto.Garbling.WRK17.AuthBit`, `Cslib.Crypto.Garbling.WRK17.Opening`,
  `Cslib.Crypto.Garbling.WRK17.label`: authenticated bits, openings, and Free-XOR wire labels.
* `Cslib.Crypto.Garbling.WRK17.Row`, `Cslib.Crypto.Garbling.WRK17.WireState`,
  `Cslib.Crypto.Garbling.WRK17.AndGate`, `Cslib.Crypto.Garbling.WRK17.Preproc`,
  `Cslib.Crypto.Garbling.WRK17.Garbled`, `Cslib.Crypto.Garbling.WRK17.garble`,
  `Cslib.Crypto.Garbling.WRK17.trace`, `Cslib.Crypto.Garbling.WRK17.eval`: garbled rows,
  AND-gate indices, preprocessing, garbling, and evaluation with abort.

## Main results

* `Cslib.Crypto.Garbling.WRK17.label_add`,
  `Cslib.Crypto.Garbling.WRK17.open_forge_prob_eq`: Free-XOR linearity and exact `1 / |F|`
  single-bit IT-MAC unforgeability.
* `Cslib.Crypto.Garbling.WRK17.card_andGate_rows`,
  `Cslib.Crypto.Garbling.WRK17.Preproc.mkHonest_valid`,
  `Cslib.Crypto.Garbling.WRK17.evalAllWires_eq_some_iff`: four garbled rows per AND gate (zero
  per XOR gate), honest preprocessing validity, and exact characterization of non-aborting wire
  evaluation.
* `Cslib.Crypto.Garbling.WRK17.eval_correct`,
  `Cslib.Crypto.Garbling.WRK17.trace_honest_or_first_flipped_gate`,
  `Cslib.Crypto.Garbling.WRK17.eval_maliciousGarbler_unique_deltaB`,
  `Cslib.Crypto.Garbling.WRK17.eval_rekeyB_maliciousGarbler_sound_le`: full-circuit correctness and
  information-theoretic online output soundness `≤ 1 / |F|`.

## References

* [X. Wang, S. Ranellucci, J. Katz, *Authenticated Garbling and Efficient Maliciously Secure
  Two-Party Computation*][WangRanellucciKatz2017]
* [J. B. Nielsen, P. S. Nordholt, C. Orlandi, S. S. Burra, *A New Approach to Practical
  Active-Secure Two-Party Computation*][NielsenNordholtOrlandiBurra2012]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/
