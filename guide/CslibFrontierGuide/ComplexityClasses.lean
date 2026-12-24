/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicSpace
import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE
import CslibFrontier.Computability.Complexity.Classes.IP.Shamir
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.PCP.Completeness

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Complexity Beyond NP" =>
%%%
tag := "complexity-beyond-np"
%%%

Every complexity class in the library shares the same uniform contract as {name}`Cslib.Complexity.P`
and {name}`Cslib.Complexity.NP`: it takes an injective instance encoding `enc : α ↪ List Bool` and
returns a family of decision problems `Set (Set α)` measured on multi-tape Turing machines. That
common foundation lets space bounds, random coins, interactive proofs and probabilistically
checkable proofs compose in one chain of inclusions and separations, without bridging wrappers.

```
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicSpace
import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE
import CslibFrontier.Computability.Complexity.Classes.IP.Shamir
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.PCP.Completeness

open Cslib.Complexity Turing.MultiTapeTM
```

```lean -show
open Cslib.Complexity Turing.MultiTapeTM
```

# Space Complexity: L, NL and PSPACE
%%%
tag := "space-complexity"
%%%

Space counts distinct work-tape cells visited across every prefix of the computation; the read-only
input tape and the append-only output tape are not charged. That lets a logarithmic-space function
emit a polynomially long answer, and lets two logspace functions compose without storing the
intermediate word ({name}`ComputableInLogSpace.comp`), recomputing each requested output bit on
demand.

Deterministic logarithmic space {name}`L` consists of problems with a {name}`ComputableInLogSpace`
Boolean decider; nondeterministic logarithmic space {name}`NL` asks for a halting nondeterministic
machine visiting at most `c * (Nat.log2 n + 1)` work cells on encoded inputs of length `n`. They
sit below polynomial time ({name}`L_subset_NL`, {name}`NL_subset_P`), and {name}`L` is closed under
logspace many-one reductions ({name}`LogSpaceReducible.mem_L`).

Three landmark space theorems shape this region of the hierarchy:

* *Savitch's theorem* ({name}`NSPACE_subset_DSPACE_sq`, {name}`NPSPACE_eq_PSPACE`): midpoint
  recursion simulates nondeterministic space `s n ≥ Nat.log2 n` in deterministic space `s n ^ 2`
  without assuming space constructibility, placing {name}`NL` inside `DSPACE (log₂ n ^ 2)` and
  collapsing {name}`NPSPACE` to {name}`PSPACE`.
* *Immerman–Szelepcsényi* ({name}`NL_eq_coNL`, {name}`compl_mem_NL`): inductive counting closes
  nondeterministic logarithmic space under complement, with the complementing machine halting on
  every branch.
* *Reingold's theorem* ({name}`USTCON_mem_L`, {name}`USTCON_logSpaceComplete_SL`, {name}`SL_eq_L`):
  undirected `s`–`t` connectivity is decidable in deterministic logarithmic space via zig-zag
  expander powering. Native symmetric logspace {name}`SL` is defined directly by finite-state
  symmetric multi-tape Turing machines ({name}`Turing.MultiTapeSTM`), with {name}`USTCON`
  logspace-complete for {name}`SL` and {name}`SL` collapsing to {name}`L`.

```lean
section
variable {α : Type} (enc : α ↪ List Bool)

example {s : ℕ → ℕ} (hs : ∀ n, Nat.log2 n ≤ s n) :
    NSPACE enc s ⊆ DSPACE enc (fun n => s n ^ 2) :=
  NSPACE_subset_DSPACE_sq hs

example : NPSPACE enc = PSPACE enc := NPSPACE_eq_PSPACE

example : NL enc = coNL enc := NL_eq_coNL

example : SL enc = L enc := SL_eq_L

end
```

Together with {name}`NP_subset_PSPACE` and {name}`PSPACE_subset_EXP`, the deterministic and
nondeterministic skeleton runs `L ⊆ NL ⊆ P ⊆ NP ⊆ PSPACE ⊆ EXP` at every encoding:

```lean
example {α : Type} (enc : α ↪ List Bool) : L enc ⊆ EXP enc :=
  L_subset_NL.trans <| NL_subset_P.trans <|
    P_subset_NP.trans <| NP_subset_PSPACE.trans PSPACE_subset_EXP
```

# Randomness: RP, ZPP, BPP and Sipser–Lautemann
%%%
tag := "randomized-complexity"
%%%

Randomized polynomial-time classes are defined through deterministic polynomial-time verifiers
`V : α × List Bool → Bool` that read an instance together with a uniform random string of length
`p.eval (enc a).length`:

* {name}`BPP` requires two-sided bounded error ({name}`BoundedErrorAt`): on every instance `a`, at
  least two thirds of the random strings of length `p.eval (enc a).length` yield the right Boolean
  answer. Negating the verifier closes {name}`BPP` under complement ({name}`compl_mem_BPP`).
* {name}`RP` requires one-sided error: at least half of the random strings accept every member, and
  none accept a non-member. Every accepting random string is an {name}`NP` witness
  ({name}`RP_subset_NP`), and probability amplification places {name}`RP` inside {name}`BPP`
  ({name}`RP_subset_BPP`).
* {name}`ZPP` is defined by zero-error `Option Bool` verifiers (never returning the wrong bit, and
  answering `some _` on at least half the random strings), and coincides with `RP ∩ coRP`
  ({name}`ZPP_eq_RP_inter_coRP`).

While whether `BPP = P` is open, the *Sipser–Gács–Lautemann theorem* places {name}`BPP` inside
the second level of the polynomial hierarchy ({name}`BPP_subset_SigmaP_two_inter_PiP_two`): after
amplification, a polynomial number of random shifts of the accepting set covers the entire cube on
yes-instances, while no such family of shifts can cover the cube on no-instances.

```lean
section
variable {α : Type} (enc : α ↪ List Bool)

example : RP enc ⊆ NP enc := RP_subset_NP

example : RP enc ⊆ BPP enc := RP_subset_BPP

example : BPP enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  BPP_subset_SigmaP_two_inter_PiP_two

example : BPP enc ⊆ PSPACE enc :=
  BPP_subset_SigmaP_two.trans (SigmaP_subset_PSPACE 2)

end
```

# Interactive Proofs and the PCP Theorem
%%%
tag := "interactive-and-pcp"
%%%

Giving a randomized polynomial-time verifier either interaction with an unbounded prover or
random access to a static proof yields two classic characterizations.

In {name}`IP`, a single strict polynomial-time probabilistic oracle machine exchanges polynomially
many messages with an arbitrary stateful prover using private fair coins, accepting every member
with probability at least `2 / 3` for some honest prover and accepting every non-member with
probability at most `1 / 3` against _every_ prover. Evaluating all prover strategies fits in
polynomial space ({name}`IP_subset_PSPACE`), while arithmetizing totally quantified Boolean
formulas ({name}`TQBF_mem_IP`) and reducing {name}`PSPACE` to `TQBF` ({name}`TQBF_pspaceHard`)
gives *Shamir's theorem* ({name}`IP_eq_PSPACE`):

```lean (name := shamirThm)
#check @IP_eq_PSPACE
```
```leanOutput shamirThm
@IP_eq_PSPACE : ∀ {α : Type} (enc : α ↪ List Bool), IP enc = PSPACE enc
```

Because the `TQBF` protocol achieves completeness `1`, factoring an arbitrary {name}`IP` language
through {name}`PSPACE` and back upgrades it to perfect completeness
({name}`IP_eq_setOf_isInteractiveProof_one`), and places all of {name}`PH`—in particular
{name}`coNP`—inside {name}`IP` ({name}`PH_subset_IP`, {name}`coNP_subset_IP`).

In {name}`PCP` `r q enc`, a polynomial-time verifier tosses `O(r n)` random bits, makes `O(q n)`
nonadaptive bit queries into a static proof string, accepts every member with probability `1` on
some proof, and accepts every non-member with probability at most `1 / 2` on every proof. Dinur's
combinatorial gap amplification yields the *PCP theorem* ({name}`NP_eq_PCP_log`):

```lean (name := pcpThm)
#check @NP_eq_PCP_log
```
```leanOutput pcpThm
@NP_eq_PCP_log : ∀ {Input : Type} (input : Input ↪ List Bool),
  NP input = PCP (fun n => Nat.log 2 n + 1) (fun x => 1) input
```

At the relation level, {name}`exists_pcpVerifier_of_npRelation` also provides a polynomial-time
proof compiler sending any {name}`NPRelation` witness directly to an accepted PCP proof table.

# Encoding-Uniform Inclusions vs. Separations on `encBits`
%%%
tag := "encodings-and-separations"
%%%

Look closely at the quantifiers above: inclusions and collapses such as `NL enc = coNL enc`,
`IP enc = PSPACE enc` and `NP enc = PCP … enc` hold for *every* type `α` and *every* injective
encoding `enc : α ↪ List Bool`. A simulation wraps a machine running on `enc a`, never needing to
produce new instances of `α` from raw bit strings.

Strict hierarchy separations cannot quantify over all `α` and `enc`: when `α` is finite (such as
`Unit` or `Bool`), every subset `A : Set α` is decided by a finite lookup table in constant space
and constant time, so `L enc = P enc = PSPACE enc = EXP enc`! Diagonalization needs infinitely many
words to assign machines to inputs, so hierarchy theorems are stated on raw bit strings under
{name}`encBits`:

```lean
example : P encBits ⊂ EXP encBits := P_ssubset_EXP

example : NL encBits ⊂ PSPACE encBits := NL_ssubset_PSPACE

/-- On `Unit`, by contrast, `P` and `EXP` coincide (every subset is in `P`). -/
example : P encUnit = EXP encUnit := by
  apply Set.Subset.antisymm P_subset_EXP
  intro A _
  by_cases h : () ∈ A
  · exact ⟨fun _ => true, by fun_prop, fun ⟨⟩ => by simp [h]⟩
  · exact ⟨fun _ => false, by fun_prop, fun ⟨⟩ => by simp [h]⟩
```

Because `NL ⊆ P ⊆ NP ⊆ PSPACE`, the strict inclusion {name}`NL_ssubset_PSPACE` forces at least one
link in that chain to be strict on bit strings, even though we do not know which one.

# Walkthrough: Two Step-by-Step Proofs
%%%
tag := "complexity-walkthrough"
%%%

## Putting a Language in `L` and Reducing to It
%%%
tag := "walkthrough-logspace"
%%%

Let us prove that the set of paired bit strings whose second component begins with `true` lies in
{name}`L`, and reduce `{w | w.headD false = true}` to it in logarithmic space. Logspace word
combinators are registered with `fun_prop` once
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words` is imported:

```lean
namespace LogSpaceDemo

/-- Pairs of bit words whose second word begins with `true`. -/
def SecondStartsTrue : Set (List Bool × List Bool) :=
  {p | p.2.headD false = true}

theorem secondStartsTrue_mem_L :
    SecondStartsTrue ∈ L (encProd encBits encBits) := by
  -- Goal: `∃ f, ComputableInLogSpace f (encProd encBits encBits) encBool ∧ _`
  -- Read the leading bit of the second component with `List.headD false`.
  refine ⟨fun p => p.2.headD false, ?_, ?_⟩
  · -- Goal 1 (cost): compose second projection and `headD` in logspace.
    show ComputableInLogSpace
      (fun p : List Bool × List Bool => p.2.headD false)
      (encProd encBits encBits) encBool
    fun_prop
  · -- Goal 2 (correctness): membership matches `p.2.headD false = true`.
    intro p
    show p.2.headD false = true ↔ p.2.headD false = true
    rfl

/-- Doubling a word reduces `{w | w.headD false = true}` to `SecondStartsTrue`
in logspace, recomputing bits on demand instead of storing the pair. -/
theorem startsTrue_logSpaceReducible :
    LogSpaceReducible encBits (encProd encBits encBits)
      {w : List Bool | w.headD false = true} SecondStartsTrue := by
  refine ⟨fun w => (w, w), ?_, ?_⟩
  · show ComputableInLogSpace (fun w : List Bool => (w, w))
      encBits (encProd encBits encBits)
    fun_prop
  · intro w
    show w.headD false = true ↔ (w, w) ∈ SecondStartsTrue
    rfl

end LogSpaceDemo
```

## Proving a Separation and a Conditional Consequence
%%%
tag := "walkthrough-separation"
%%%

Next, let us prove two structural facts step by step: first, that at least one of `NL ≠ P` and
`P ≠ PSPACE` holds on bit strings; second, that Shamir's theorem transports the strict separation
{name}`NL_ssubset_PSPACE` directly to interactive proofs (`NL ⊂ IP`):

```lean
/-- Either `NL encBits ≠ P encBits` or `P encBits ≠ PSPACE encBits`. -/
theorem nl_ne_P_or_P_ne_PSPACE :
    NL encBits ≠ P encBits ∨ P encBits ≠ PSPACE encBits := by
  -- Prove the disjunction by contradiction.
  by_contra h
  -- Push negation through `∨` to get two equalities.
  push Not at h
  show False
  obtain ⟨hNLP, hPPS⟩ := h
  -- Combine `hNLP : NL = P` and `hPPS : P = PSPACE` into `NL = PSPACE`.
  have hEq : NL encBits = PSPACE encBits := hNLP.trans hPPS
  -- Contradict the unconditional space separation `NL ⊂ PSPACE`.
  exact NL_ssubset_PSPACE.ne hEq

/-- Interactive proofs strictly contain `NL` on bit strings (`NL ⊂ IP`). -/
theorem NL_ssubset_IP : NL encBits ⊂ IP encBits := by
  -- Rewrite the right-hand side along Shamir's theorem `IP = PSPACE`.
  rw [IP_eq_PSPACE]
  show NL encBits ⊂ PSPACE encBits
  exact NL_ssubset_PSPACE
```

Notice how `rw [IP_eq_PSPACE]` works directly because {name}`IP` and {name}`PSPACE` are ordinary
sets of languages `Set (Set (List Bool))` equal by {name}`Set.Subset.antisymm`—no custom
equivalence relation is needed to substitute one class for another.
