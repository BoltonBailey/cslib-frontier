/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.WireClasses
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Amplification
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.GroupWord
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Separations

/-!
# Amplifying lower bounds by means of self-reducibility

Allender and Koucký show that for problems admitting linear-size *strong downward self-reductions*—
bounded-depth circuits that compute the `n`-bit slice using oracle gates for slices of length at
most `n ^ ε`—membership in a constant-depth circuit class such as `TC⁰` or `ACC⁰` forces circuits
of size `O(n ^ (1 + ε'))` for *every* `ε' > 0` [AllenderKoucky2010, Section 4, Theorem 16, p. 18].
By contraposition, a single lower bound of `Ω(n ^ (1 + ε'))` with an exponent `ε' > 0` independent
of the circuit depth amplifies immediately to a superpolynomial lower bound and separates the
circuit classes [AllenderKoucky2010, Section 4, Corollary 17, p. 18].

**Model note.** All circuit classes (`AC0`, `ACC0`, `TC0`, `TC0Wires`, `NC 1`) and self-reductions
here are nonuniform, matching the nonuniform case of
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]. Note that `TC0` in
`CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count (`ConstDepth`) and
permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires` enforces polynomial
wire count (`Circuit.totalFanIn`), matching Allender–Koucký's wire-count measure for `TC⁰`; both
satisfy `TC0Wires ⊆ TC0 ⊆ NC 1` via `TC0_subset_NC_one`. In `groupWordLanguage enc`, invalid
`k`-bit blocks are decoded to `1 : G`, trailing `|w| % k` bits are ignored, and inputs with
`|w| < k` (or any input when `k = 0`) have empty block product `1` (hence are accepted).

**Relation to other word-problem formalizations.**
`Cslib.Complexity.wordProblemS5`
(`CslibFrontier/Computability/Complexity/Problems/WordProblem.lean`) encodes `S₅` elements as
`25`-bit `5 × 5` permutation matrices, prepends a target permutation `(m, m₁, …, mₙ)` for
`m = m₁ ⋯ mₙ`, and rejects malformed words;
`CslibFrontier/Computability/Circuit/Boolean/Oracle/WordProblem.lean` proves downward
self-reducibility of monoid and `S₅` word problems using an auxiliary multi-bit product oracle
(`productBits`). By contrast, `groupWordLanguage enc` here is parametric over an arbitrary group
`G` and injective `k`-bit encoding `enc : G ↪ BitString k` (instantiated uniformly for both
`parity` at `k = 1` and `s5WordLanguage` at the `15`-bit encoding `encPermFive`), tests identity
products `g₁ ⋯ gₘ = 1` with total padding semantics at every length `n`, and establishes *pure*
strong downward self-reducibility using the language itself as oracle.

## Module layout

* `SelfReducibilityAmplification.WireClasses`: wire-bounded constant-depth classes
  (`ConstDepthWires`, `TC0Wires`) and inclusions (`AC0 ⊂ ACC0 ⊆ TC0Wires ⊆ TC0 ⊆ NC 1`).
* `SelfReducibilityAmplification.Amplification`: pure and threshold downward self-reducibility,
  iterated square-root self-reduction (`StronglyDownwardSelfReducible.of_sqrt_step`), upper-bound
  compression, and contrapositive lower-bound amplification against `TC0`, `TC0Wires`, and `ACC0`.
* `SelfReducibilityAmplification.GroupWord`: binary-encoded finite-group identity word languages
  (`groupWordLanguage`), block algebra, and membership in `NC 1`.
* `SelfReducibilityAmplification.Separations`: strong downward self-reducibility of finite-group
  word problems, unconditional `parity` wire compression, and `s5WordLanguage` Barrington hardness
  and `TC⁰`/`ACC⁰` vs. `NC¹` separation bridges.

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthWires`, `Cslib.Circuits.Boolean.TC0Wires`: constant-depth
  circuits with polynomially bounded gate and wire counts.
* `Cslib.Circuits.Boolean.PureDownwardSelfReducible`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible`: pure and strong downward self-reducibility
  [AllenderKoucky2010, Section 3, Definitions 4–5, p. 10].
* `Cslib.Circuits.Boolean.Threshold.OracleOp`,
  `Cslib.Circuits.Boolean.Threshold.oracleSignature`,
  `Cslib.Circuits.Boolean.Threshold.oracleInterpretation`,
  `Cslib.Circuits.Boolean.Threshold.DownwardSelfReducible`: threshold-circuit downward
  self-reducibility [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.groupWordLanguage`, `Cslib.Circuits.Boolean.encPermFive`,
  `Cslib.Circuits.Boolean.s5WordLanguage`: binary-encoded finite-group word languages and the `S₅`
  word language.

## Main results

* `Cslib.Circuits.Boolean.AC0_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.AC0Mod_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.TC0Wires_eq_constDepthWires_threshold`,
  `Cslib.Circuits.Boolean.ACC0_subset_TC0Wires`,
  `Cslib.Circuits.Boolean.TC0Wires_subset_NC_one`: wire-bounded class characterizations and
  inclusions [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.of_sqrt_step`: iterating an `O(√n)`-query
  pure self-reduction of adaptivity at most `2` gives strong downward self-reducibility of depth
  `O(1 / ε)` and linear gate/wire count.
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le`:
  Allender–Koucký upper-bound compression to `O(s n · n ^ ε)` wires and gates
  [AllenderKoucky2010, Theorem 16, p. 18].
* `Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
  `Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible`: amplification for
  bounded-depth threshold downward self-reductions.
* `Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound`: contrapositive lower-bound
  amplification from `Ω(n ^ (1 + ε))` to class non-membership
  [AllenderKoucky2010, Corollary 17, p. 18].
* `Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage`: finite-group word
  problems lie in `NC 1` and are strongly downward self-reducible (after
  [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]).
* `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity`,
  `Cslib.Circuits.Boolean.parity_mem_TC0Wires`,
  `Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le`: unconditional strong downward
  self-reducibility and `O(n ^ (1 + ε))` threshold wire bound for `parity` [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage`,
  `Cslib.Circuits.Boolean.TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound`,
  `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`:
  Allender–Koucký separation bridges [AllenderKoucky2010, Corollary 17(1), p. 18] strictly
  separating `TC⁰` (gate- and wire-bounded) and `ACC⁰` from `NC¹` from depth-independent
  `Ω(n ^ (1 + ε))` lower bounds on `s5WordLanguage`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [D. A. M. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
-/
