/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.PackingParameters
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Uniform native initialization of packed field parameters

Both fan-in and value width are runtime binary naturals. Initialization computes their chunk
width, ceiling chunk count, alphabet size and the exact least sufficient prime used by the
packed algebra. Primality uses a divisor-counter loop; the bounded first-prime search stores
only its two binary counters. No table of candidates or divisors is constructed.

The space certificate is linear in the binary encoding of `(d,b)`, including output storage.
Running time is deliberately unrestricted. This initializes the parameters; it does not claim
the remaining implicit evaluator or its transition certificates.
-/

public section

namespace Cslib.TreeEval.Ary.Packed

open Turing MultiTapeTM ComputableInSpaceWithOutput

/-- Runtime chunk width is computed by measuring the binary product, not by a finite lookup. -/
@[local fun_prop] theorem chunkWidth_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => chunkWidth q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  space [chunkWidth]

/-- Ceiling division uses binary addition, predecessor and division at runtime. -/
@[local fun_prop] theorem chunkCount_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => chunkCount q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  refine ComputableInSpaceWithOutput.of_enc_eq
    (f := fun q => (q.2 + chunkWidth q.1 q.2 - 1) / chunkWidth q.1 q.2) (by space) fun q => by
    rw [chunkCount, Nat.ceilDiv_eq_add_pred_div]

/-- The chunk alphabet size has only `chunkWidth + 1` binary digits. -/
@[local fun_prop] theorem alphabetSize_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => 2 ^ chunkWidth q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  refine budget_natPow_variable (budget_const (encB := encNat) 2)
    chunkWidth_inSpace ?_
  refine .of_le_linear 8 8 fun q => ?_
  have hm := Nat.size_mul_le q.1 q.2
  have hlen := length_encNat_le_self (chunkWidth q.1 q.2)
  have htwo : (encNat 2).length = 2 := rfl
  enc_len [length_encNat_eq_size, chunkWidth, htwo] at *

/-- The corrected strict degree threshold is computed from the runtime packed parameters. -/
@[local fun_prop] theorem gateDegree_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => gateDegree q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  space [gateDegree]

/-- A concrete bounded search computes the same least prime as the algebraic construction. -/
theorem fieldModulus_eq_boundedFirstPrime (d b : ℕ) :
    fieldModulus d b = PrimeSearch.boundedFirstPrime (gateDegree d b + 2)
      (2 * (gateDegree d b + 1)) := by
  symm
  apply PrimeSearch.boundedFirstPrime_eq_find
    (gateDegree d b + 2) (2 * (gateDegree d b + 1))
    (Nat.exists_infinite_primes (gateDegree d b + 2))
  exact fieldModulus_le d b

/-- Native initialization finds the exact selected prime in binary-input-linear space.
The hidden constant is uniform in both runtime parameters. -/
@[local fun_prop] theorem fieldModulus_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => fieldModulus q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  have hargs : ComputableInSpaceWithOutput
      (fun q : ℕ × ℕ => (gateDegree q.1 q.2 + 2, 2 * (gateDegree q.1 q.2 + 1)))
      (encProd encNat encNat) (encProd encNat encNat)
      (fun q => (encProd encNat encNat q).length) := by
    space
  exact (budget_comp_linear PrimeSearch.boundedFirstPrime_inSpace hargs).of_enc_eq fun q =>
    congrArg encNat (fieldModulus_eq_boundedFirstPrime q.1 q.2)

/-- Width, chunk count, alphabet size and modulus, all initialized from runtime parameters. -/
@[expose] def parameters (d b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (chunkWidth d b, chunkCount d b, 2 ^ chunkWidth d b, fieldModulus d b)

/-- Framed binary encoding of width, chunk count, alphabet size and modulus. -/
abbrev encParameters : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

/-- All four parameters can be initialized uniformly with their encoded output charged. -/
theorem parameters_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => parameters q.1 q.2)
      (encProd encNat encNat) encParameters (fun q => (encProd encNat encNat q).length) := by
  space [parameters]

end Cslib.TreeEval.Ary.Packed
