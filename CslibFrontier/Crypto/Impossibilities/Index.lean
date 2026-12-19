/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Cryptographic Impossibility Results Index

This lightweight documentation hub indexes the formal cryptographic impossibility and
separation results developed across `CslibFrontier.Crypto`. It deliberately imports only
`CslibFrontier.Init` (no heavy public re-exports) so downstream modules can reference this
index without pulling in transitive cryptographic dependencies.

## Indexed Results

* `CslibFrontier.Crypto.Impossibilities.GoldreichOren` —
  **Goldreich–Oren (1994)** (uniform strict-PPT step; expected-polynomial-time simulation open
  under `#5293`): every language admitting a 2-round auxiliary-input zero-knowledge interactive
  proof (with nontrivial constant gap between completeness and unbounded-prover soundness) lies in
  `Cslib.Complexity.BPP` (`mem_BPP_of_twoRound_auxInputZeroKnowledge`,
  `not_exists_twoRound_auxInputZeroKnowledge_of_not_mem_BPP`).
* `CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk` and
  `CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk.HashVerifier` —
  **Goldreich–Krawczyk (1996)** (uniform strict-PPT black-box zero-knowledge step;
  expected-polynomial-time simulation open under `#5293`): every language admitting a 3-round
  public-coin interactive proof with negligible soundness (or sufficiently small
  `q · s + 1 / |Challenge|`) and uniform strict-PPT black-box zero knowledge against
  polynomial-time keyed challenge verifiers lies in `Cslib.Complexity.BPP`, proved via
  `(q + 1)`-wise independent polynomial hashing (`mem_BPP_of_blackBoxZeroKnowledge`,
  `mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap`,
  `not_exists_threeRound_blackBoxZeroKnowledge_of_not_mem_BPP`,
  `NP_subset_BPP_of_forall_threeRound_blackBoxZeroKnowledge`).
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment` —
  **Canetti–Fischlin (2001)** (special case): impossibility of plain-model UC commitment in the
  one-message/one-opening call-bounded statistical setting (general bilateral protocols and the
  computational setting remain open under `#8377`, `#11047`).
* `CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BarakMahmoody` —
  **Impagliazzo–Rudich (1989) / Barak–Mahmoody (2009)** (intermediate step): random-oracle
  key-exchange query lower bound for seminormal-form protocols (`P.IsSeminormal`, tracked under
  `#13735`), rather than the full arbitrary-round black-box separation from one-way functions.
-/
