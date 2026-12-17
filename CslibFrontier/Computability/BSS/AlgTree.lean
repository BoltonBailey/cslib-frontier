/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import CslibFrontier.Computability.BSS.Trace
public import CslibFrontier.Computability.BSS.Machine
public import CslibFrontier.Computability.BSS.SumFP

/-!
# Field-polymorphic algebraic computation trees and uniform BSS machines

Umbrella module re-exporting the algebraic computation tree and uniform Blum–Shub–Smale machine
hierarchy ([BlumShubSmale1989; Burgisser2000; Meer2000; Strassen1973b]):

* `CslibFrontier.Computability.BSS.Defs`: lightweight core syntax, operational semantics, and
  `ADT_poly` for scope-indexed `AlgArg K σ k` and `AlgTree K σ α β k` (zero polynomial, circuit,
  or permanent/Hamiltonian-cycle dependencies).
* `CslibFrontier.Computability.BSS.Trace`: symbolic polynomial-fraction (`SymRat`) tracing modulo
  prime predicates, simultaneous circuit `Synthesis`, division-free degree bounds, and generic-path
  / Schwartz–Zippel rational extraction.
* `CslibFrontier.Computability.BSS.Machine`: canonical uniform `BSSMachine`, depth-`≤ fuel`
  unrolling into `AlgTree`, and complexity classes `P_BSS_poly`, `FP_BSS`, `FP_BSS_poly`,
  `FP_ADT_poly`, `SumFP_BSS`, `SumFP_BSS_poly`, and `SumFP_ADT_poly`.
* `CslibFrontier.Computability.BSS.SumFP`: explicit uniform `O(n²)` BSS machines placing
  `permFamily K` and `hcFamily K` in `SumFP_BSS K`.

Callers needing only the core algebraic tree definitions should import
`CslibFrontier.Computability.BSS.Defs` directly.

## References

* [L. Blum, M. Shub, S. Smale, *On a Theory of Computation and Complexity over the Real Numbers*]
  [BlumShubSmale1989] (uniform BSS register-machine model; primary text not checked for
  section-level locators)
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (algebraic classes and Boolean-sum counting class `∑·FP_K`)
* [K. Meer, *Counting Problems over the Reals*][Meer2000] (contrasted discrete root-counting
  `#P_K`; primary text not checked for section-level locators)
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/
