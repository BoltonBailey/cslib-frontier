/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "First Steps" =>
%%%
tag := "first-steps"
%%%

This chapter takes you from an empty Lean file to a checked complexity proof: adding
`cslib-frontier` to a project, picking the right import, reading the library's namespaces and
encodings, choosing an execution model, and proving step by step that a decision problem lies in
{name}`Cslib.Complexity.P` and {name}`Cslib.Complexity.NP`.

# Adding the Dependency and Importing Modules
%%%
tag := "first-steps-setup"
%%%

To use `cslib-frontier` from your own Lake project, pick a commit from `main`, copy that commit's
`lean-toolchain` into your project directory, and add a `[[require]]` entry to `lakefile.toml`:

```
[[require]]
name = "cslib-frontier"
git = "https://github.com/cslib-community/cslib-frontier"
rev = "<full-commit-sha>"
```

Run `lake update cslib-frontier` followed by `lake build`. CSLib and Mathlib come along as
transitive dependencies; if your project also lists either directly, match its revision to the one
in `cslib-frontier`'s `lake-manifest.json`. When working inside a checkout of `cslib-frontier`
itself, run `scripts/cache/ensure.sh` first so Lake restores prebuilt artifacts instead of
compiling the library from scratch.

Import only the modules your file needs. The umbrella `import CslibFrontier` loads thousands of
modules across algorithms, complexity, cryptography and logic, which is far heavier than an
ordinary file requires. The examples in this chapter use just three imports:

```
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

open Cslib.Complexity Turing.MultiTapeTM
```

```lean -show
open Cslib.Complexity Turing.MultiTapeTM
```

# Namespaces and Exploring Declarations
%%%
tag := "first-steps-namespaces"
%%%

Every module path begins with `CslibFrontier.` and mirrors the layout of upstream CSLib, so a file
can move into CSLib by rewriting `CslibFrontier.` to `Cslib.`. Inside a module, declarations
already wear their upstream namespaces:

* `Turing` and `Turing.MultiTapeTM` for Turing machines, bit-string encodings, and resource
  predicates such as {name}`ComputableInPolyTime` and `ComputableInLogSpace`;
* `Cslib.Complexity` for complexity classes ({name}`P`, {name}`NP`, `L`, `BPP`, `PSPACE`, `IP`),
  decision problems and reductions;
* `Cslib.Crypto` and `Cslib.Probability` (with `ProbComp`) for randomized programs, security games
  and cryptographic primitives;
* `Cslib.Algorithms`, `Cslib.WordRAM`, `Cslib.BitString`, `Cslib.GameTheory`,
  `Cslib.MachineLearning` and `Cslib.Logic` for algorithms, machine models, Boolean analysis,
  economics, learning and logic.

Use `#check` to inspect a declaration's signature, `#eval` to run executable definitions on small
inputs, and `decide` (or `decide +kernel` for larger terms) to turn a concrete computation into a
kernel-checked proof:

```lean (name := checkNP)
#check @NP
```
```leanOutput checkNP
@NP : {α : Type u_1} → (α ↪ List Bool) → Set (Set α)
```

```lean (name := evalEncNat)
#eval encNat 13
```
```leanOutput evalEncNat
[true, false, true, true]
```

```lean
example : (encNat 13).length = 4 := by decide +kernel
```

Notice that {name}`encNat` writes natural numbers in little-endian binary without trailing `false`
bits (`13 = 1 + 4 + 8`), so `0` encodes to `[]` and positive `n` has length `Nat.log2 n + 1`. To
search across the entire library, open the
[API documentation search](https://www.cslib.io/cslib-frontier/search.html). In this guide,
hovering over any highlighted identifier shows its type and docstring, and clicking jumps to its
API entry.

# Encodings and Domain Records
%%%
tag := "first-steps-encodings"
%%%

An encoding has type `α ↪ List Bool`: an injective function into bit lists. Complexity classes take
the encoding explicitly because representation affects cost. Compare binary {name}`encNat` with
unary {name}`encUnary`:

```lean (name := evalUnaryVsBinary)
#eval (encNat 6, encUnary 6)
```
```leanOutput evalUnaryVsBinary
([false, true, true], [true, true, true, true, true, true])
```

Compound encodings are built from {name}`encProd`, {name}`encList`, {name}`encSilentOption`,
{name}`encSum` and {name}`encBits` (the identity embedding on `List Bool`). To pair two words
injectively without losing where the first ends, {name}`encProd` self-delimits its first argument
by prefixing each of its bits with `true` and appending a terminating `false` (here `[false]`
becomes `[true, false, false]`), then appends the second argument unframed (`encNat 6 =
[false, true, true]`):

```lean (name := evalPairLayout)
#eval encProd encBool encNat (false, 6)
```
```leanOutput evalPairLayout
[true, false, false, false, true, true]
```

For domain objects and problem instances, define a named `structure` rather than nesting anonymous
tuples, and derive its encoding inside a namespace with `enc_structure`. The command builds the
injective right-nested tuple embedding together with `@[simp]` unfolding, field-length bounds, and
scoped `fun_prop` certificates for every field projection and the constructor:

```lean
namespace Quickstart

/-- A list of natural numbers paired with a threshold to meet. -/
structure ThresholdQuery where
  /-- Candidate values, encoded in binary. -/
  items : List ℕ
  /-- Minimum required value, encoded in binary. -/
  bound : ℕ

enc_structure encThresholdQuery : ThresholdQuery where
  items : (encList encNat), bound : encNat

example (q : ThresholdQuery) :
    encThresholdQuery q =
      encProd (encList encNat) encNat (q.items, q.bound) :=
  encThresholdQuery_apply q

example : ComputableInPolyTime
    (fun q : ThresholdQuery => q.bound + 1)
    encThresholdQuery encNat := by
  fun_prop

end Quickstart
```

Because `enc_structure` registers its certificates as `scoped` `fun_prop` rules, opening
`Quickstart` activates automatic projection and constructor reasoning everywhere downstream.

# Choosing an Execution Model
%%%
tag := "first-steps-models"
%%%

Different theorems in computer science measure different resources, so the library separates
functional meaning from cost and states each resource bound in a model where the semantics itself
enforces the charge:

* *Pure functions and predicates* state what an algorithm computes (`Algorithms/Lean`, `Logics`,
  `Foundations`, `GameTheory`, `MachineLearning`) with zero machine overhead.
* *Multi-tape Turing machines* (`ComputableInPolyTime`, `ComputableInLogSpace`, `ComputableInO`)
  back complexity classes (`P`, `NP`, `L`, `NL`, `PSPACE`, `EXP`) and reductions. Tactics such as
  `fun_prop`, `polytime` and `space` assemble certificates compositionally without hand-writing
  state transitions.
* *Word-RAM programs* (`Cslib.WordRAM`, `RAMTIME`) certify concrete algorithm running times and
  memory layouts as instruction counts at an explicit word width.
* *Query trees* (`Cslib.FreeM` in `Algorithms/Lean/Query`) count exact oracle or comparison
  calls when the theorem itself is a query bound (such as sorting comparisons or binary search).
* *Probabilistic and oracle programs* (`ProbComp`, `OracleComp`, `IsPPT`, `IsPPTOn`) express
  randomized algorithms, interactive verifiers and cryptographic games and reductions; the `ppt`
  tactic proves strict polynomial-time bounds while `ProbComp.eval` maps programs to `PMF` laws.

Hand-placed tick monads are never used: every running-time claim comes from a machine model.

# Your First Proof, Step by Step
%%%
tag := "first-steps-proof"
%%%

Let us prove that deciding whether a `Quickstart.ThresholdQuery` contains an entry at least as
large as its threshold belongs to {name}`P`, and hence to {name}`NP`.

```lean -show
open Quickstart
```

## Step 1: Define the Problem and an Executable Decider
%%%
tag := "first-steps-step1"
%%%

A decision problem is a `Set ThresholdQuery`. Next to it, write a plain Boolean function `check`
using standard `List` combinators, and sanity-check both positive and negative instances:

```lean
namespace Quickstart

/-- Queries whose list contains at least one entry `≥ bound`. -/
def MeetsBound : Set ThresholdQuery :=
  {q | ∃ x ∈ q.items, q.bound ≤ x}

/-- Executable decider scanning `q.items` for an entry `≥ q.bound`. -/
def check (q : ThresholdQuery) : Bool :=
  q.items.any fun x => decide (q.bound ≤ x)

example : check ⟨[2, 5, 9], 6⟩ = true := by decide
example : check ⟨[2, 5, 9], 10⟩ = false := by decide
example : check ⟨[], 0⟩ = false := by decide

end Quickstart
```

## Step 2: Prove Correctness by Following the Goal State
%%%
tag := "first-steps-step2"
%%%

Correctness asks for `∀ q, q ∈ MeetsBound ↔ check q = true`. Watching how each tactic transforms
the goal state makes the proof transparent:

1. After `intro q`, the goal is `q ∈ MeetsBound ↔ check q = true`.
2. Unfolding `MeetsBound` and `check` exposes set membership on the left,
   `(∃ x ∈ q.items, q.bound ≤ x)`, and `List.any` on the right,
   `(q.items.any fun x => decide (q.bound ≤ x)) = true`.
3. Rewriting with {name}`List.any_eq_true` converts `(l.any p) = true` into `∃ x ∈ l, p x = true`,
   and {name}`decide_eq_true_eq` turns `decide (q.bound ≤ x) = true` into `q.bound ≤ x`.
4. Both sides are now identical, closing the equivalence.

In Lean, `show` annotations let us verify each intermediate shape right inside the proof:

```lean
namespace Quickstart

theorem mem_meetsBound_iff (q : ThresholdQuery) :
    q ∈ MeetsBound ↔ check q = true := by
  -- Unfold both definitions to expose the quantifier and `List.any`.
  unfold MeetsBound check
  show q ∈ {q : ThresholdQuery | ∃ x ∈ q.items, q.bound ≤ x} ↔
    (q.items.any fun x => decide (q.bound ≤ x)) = true
  -- Rewrite set membership and `List.any = true` into the same existential.
  rw [Set.mem_ofPred_eq, List.any_eq_true]
  show (∃ x ∈ q.items, q.bound ≤ x) ↔
    ∃ x ∈ q.items, decide (q.bound ≤ x) = true
  -- Simplify `decide (q.bound ≤ x) = true` to `q.bound ≤ x` and finish.
  simp only [decide_eq_true_eq]

end Quickstart
```

## Step 3: Certify Polynomial Time and Assemble Membership
%%%
tag := "first-steps-step3"
%%%

Next, prove that `check` runs in polynomial time under `encThresholdQuery`. Notice that the loop
body compares each list element `x` against `q.bound`, which is captured from the outer input `q`.
Unfolding `check` hands that captured-parameter scan directly to `polytime`:

```lean
namespace Quickstart

theorem computableInPolyTime_check :
    ComputableInPolyTime check encThresholdQuery encBool := by
  unfold check
  polytime

end Quickstart
```

Finally, {name}`P` membership is a three-field anonymous constructor `⟨decider, hcost, hcorrect⟩`,
and {name}`P_subset_NP` lifts any problem in {name}`P` to {name}`NP` in one line:

```lean
namespace Quickstart

theorem meetsBound_mem_P : MeetsBound ∈ P encThresholdQuery :=
  ⟨check, computableInPolyTime_check, mem_meetsBound_iff⟩

theorem meetsBound_mem_NP : MeetsBound ∈ NP encThresholdQuery :=
  P_subset_NP meetsBound_mem_P

end Quickstart
```

This separation—define the model object, prove functional correctness with ordinary Mathlib and
`List` lemmas, discharge resource bounds with domain automation (`polytime`, `space`, `ppt`), and
combine—recurs throughout every chapter that follows.
