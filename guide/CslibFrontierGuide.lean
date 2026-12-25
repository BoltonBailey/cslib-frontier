/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontierGuide.FirstSteps
import CslibFrontierGuide.NPCompleteness
import CslibFrontierGuide.ComplexityClasses
import CslibFrontierGuide.Cryptography
import CslibFrontierGuide.UniversalComposability
import CslibFrontierGuide.DifferentialPrivacy
import CslibFrontierGuide.Algorithms
import CslibFrontierGuide.Matching
import CslibFrontierGuide.Streaming
import CslibFrontierGuide.BooleanAnalysis
import CslibFrontierGuide.ErrorCorrectingCodes
import CslibFrontierGuide.GameTheoryAndLearning
import CslibFrontierGuide.FirstOrderOperators
import CslibFrontierGuide.ProofComplexity
import CslibFrontierGuide.SQL
import CslibFrontierGuide.Databases

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "A Guide to cslib-frontier" =>
%%%
shortTitle := "cslib-frontier guide"
%%%

cslib-frontier is the frontier formalization library for [CSLib][cslib], built on CSLib and
Mathlib; its scope spans computer science broadly, from algorithms, data structures and complexity
to cryptography, Boolean analysis, game theory, machine learning and logic. This guide introduces
the library one area at a time, in the order a newcomer needs it: what the objects are, how to
state an ordinary claim, and how to prove one step by step. Every Lean example is elaborated
against the library when the guide is built, so an example that no longer matches the library fails
the build.

After *First Steps*, the chapters follow four threads:

* *Computational complexity and cryptography:* *NP-Completeness* (encodings, polynomial time,
  Cook–Levin, reductions, Schaefer's dichotomy and a full `Clique` proof), *Complexity Beyond NP*
  (space classes, Savitch, Immerman–Szelepcsényi, Reingold, randomized classes, Shamir's
  `IP = PSPACE` and Dinur's PCP theorem), *Probabilistic Programs and Cryptography*
  (`ProbComp`, `ppt`, security games, explicit reductions and the assumptions inventory),
  *Universal Composability* (interactive machines, ideal functionalities, dummy adversary and
  composition, strict-PPT emulation, global setup and auditing UC theorems), and *Differential
  Privacy* (neighboring datasets, randomized response, noisy counts, composition,
  private selection and reconstruction).
* *Algorithms and data structures:* *Verified Algorithms* (pure executable algorithms, exact `FreeM`
  query/comparison bounds and machine-certified Word-RAM specifications), *Unweighted Graph
  Matching*, and *Streaming and Sketching* (the Count-Min sketch).
* *Discrete analysis, economics and learning:* *Analysis of Boolean Functions* (Fourier expansion,
  influences, noise stability, Kalai's proof of Arrow's theorem and Huang's sensitivity theorem),
  *Error-Correcting Codes* (distance, the Hamming and Singleton bounds, Reed–Solomon codes,
  Berlekamp–Welch decoding and local decoding of the Hadamard code) and *Game Theory and Learning*
  (Nash equilibria, VCG and Myerson mechanisms, selfish routing Price of Anarchy, VC dimension and
  the Fundamental Theorem of PAC Learning).
* *Logic and programming languages:* *First-Order Logic with Operators* (FO(LFP), FO(TC) and the
  Immerman–Vardi theorem), *Proof Complexity* (the pigeonhole principle in resolution, cutting
  planes and Frege systems, and width), *SQL Query Semantics* (three-valued bag semantics,
  equijoins and verified query rewrites) and *Finite Relational Queries* (joins, semijoins and
  Yannakakis' algorithm on join trees).

Names in the examples link to the [API documentation][api], which lists every declaration with its
type, docstring and source. Other entry points:

* The [library map][map] links to module groups and worked test clients by topic.
* The [results inventory][results] collects named results with their theorem names and sources.
* The [assumptions inventory][assumptions] catalogues every cryptographic hardness assumption.
* [ROADMAP.md][roadmap] records outstanding work, and [CONTRIBUTING.md][contributing] explains how
  to propose and review changes.

[cslib]: https://github.com/leanprover/cslib
[api]: https://www.cslib.io/cslib-frontier/
[map]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/README.md#library-map
[results]: https://github.com/cslib-community/cslib-frontier/blob/main/results/README.md
[assumptions]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/programs-crypto-and-probability/assumptions.md
[roadmap]: https://github.com/cslib-community/cslib-frontier/blob/main/ROADMAP.md
[contributing]: https://github.com/cslib-community/cslib-frontier/blob/main/CONTRIBUTING.md

{include 1 CslibFrontierGuide.FirstSteps}

{include 1 CslibFrontierGuide.NPCompleteness}

{include 1 CslibFrontierGuide.ComplexityClasses}

{include 1 CslibFrontierGuide.Cryptography}

{include 1 CslibFrontierGuide.UniversalComposability}

{include 1 CslibFrontierGuide.DifferentialPrivacy}

{include 1 CslibFrontierGuide.Algorithms}

{include 1 CslibFrontierGuide.Matching}

{include 1 CslibFrontierGuide.Streaming}

{include 1 CslibFrontierGuide.BooleanAnalysis}

{include 1 CslibFrontierGuide.ErrorCorrectingCodes}

{include 1 CslibFrontierGuide.GameTheoryAndLearning}

{include 1 CslibFrontierGuide.FirstOrderOperators}

{include 1 CslibFrontierGuide.ProofComplexity}

{include 1 CslibFrontierGuide.SQL}

{include 1 CslibFrontierGuide.Databases}
