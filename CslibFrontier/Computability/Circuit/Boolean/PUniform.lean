/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# P-uniform circuit families

A family of circuits `C n`, one for each input length `n`, is **P-uniform** when its serialized
code (`Circuit.code`) is computable in polynomial time from `n` written in unary, that is, from
`1ⁿ`: one polynomial-time algorithm generates the circuits for all input lengths. This is the
uniformity of [Santhanam and Williams][SanthanamWilliams2013]. Since the circuits considered have
polynomial size, it is equivalent to asking for the direct connection language of the family to lie
in `P`, the formulation that paper uses.

`PUniformSIZE s` is the class of languages decided by a P-uniform family whose circuit at every
sufficiently large length `n` has at most `s n` gates.

## Main definitions

* `Cslib.Circuits.Boolean.PUniform`: a circuit family whose codes are polynomial-time computable
  from `1ⁿ`.
* `Cslib.Circuits.Boolean.PUniformSIZE`: the languages decided by P-uniform circuits of size `s`.

## References

* [R. Santhanam, R. Williams, *On Medium-Uniformity and Circuit Lower Bounds*, CCC 2013, and its
  journal version *On Uniformity and Circuit Lower Bounds*][SanthanamWilliams2013]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Filter

/-- A circuit family `C n` over the De Morgan basis is **P-uniform** when the serialized code of
`C n` is computable in polynomial time from `n` in unary (`encUnary`), with the operations of the
basis written by `encOp`. -/
def PUniform (C : (n : ℕ) → Circuit signature n 1) : Prop :=
  Circuit.ComputableCircuitCode C encUnary encOp

/-- **P-uniform `SIZE[s]`**: the languages `L` decided, at every large length `n`, by a circuit of
at most `s n` gates taken from one P-uniform family: the circuit outputs `true` exactly on the
words of length `n` that lie in `L`. Unlike `SIZE`, the bound and the correctness are only required
for large `n`, as the asymptotic classes `O(n ^ k)` need; the family is P-uniform at every length.
For `s n = c * (n + 1) ^ k` nothing is lost: correct circuits can be written into the generator at
the finitely many small lengths, with a larger `c`. -/
def PUniformSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ C : (n : ℕ) → Circuit signature n 1, PUniform C ∧ ∀ᶠ n in atTop, (C n).size ≤ s n ∧
    ∀ x : BitString n, (C n).eval interpretation x 0 = true ↔ List.ofFn x ∈ L}

end Cslib.Circuits.Boolean
