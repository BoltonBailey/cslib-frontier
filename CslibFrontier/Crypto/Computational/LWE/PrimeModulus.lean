/-
Copyright (c) 2026 Samuel Schlesinger, real-roots. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, real-roots
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import CslibFrontier.Tactic.UniformRelabel

/-!
# Prime-modulus LWE encodings, ensembles, and search games

Framed binary encodings, sample distributions, finite search games, and asymptotic assumptions for
learning with errors over `ZMod q` with prime modulus `q`, supporting the normal-form and
search-to-decision reductions in `NormalForm` and `SearchToDecision`.

In the uniform-secret model (`realEnsemble`, `searchGame`), a sample draws a uniform secret `s`,
a uniform matrix `A`, and independent errors `e` from `noise`, encoding `[A * s + e | A]` via
`encMatrix`. In the error-secret (normal-form) model (`publicMatrixLawErrorSecret`,
`realEnsembleErrorSecret`, `searchGameErrorSecret`), `s` is instead drawn with independent
coordinates from `noise`. The comparison distribution `uniformEnsemble` encodes a uniform matrix
of the same shape.

## Main definitions

* `Cslib.Crypto.PrimeLWE.encZMod`, `Cslib.Crypto.PrimeLWE.encZModVec`,
  `Cslib.Crypto.PrimeLWE.encMatrix`: binary encodings of `ZMod q` elements, vectors, and matrices.
* `Cslib.Crypto.PrimeLWE.publicMatrixLawErrorSecret`: law of `[A * s + e | A]` with `s` drawn from
  the error distribution.
* `Cslib.Crypto.PrimeLWE.realEnsemble`, `Cslib.Crypto.PrimeLWE.realEnsembleErrorSecret`,
  `Cslib.Crypto.PrimeLWE.uniformEnsemble`: encoded matrix ensembles for uniform-secret,
  error-secret, and uniform samples.
* `Cslib.Crypto.PrimeLWE.searchGame`, `Cslib.Crypto.PrimeLWE.searchGameErrorSecret`: finite search
  games over `ZMod q` with uniform or error-distributed secrets.
* `Cslib.Crypto.PrimeLWE.PrimeDecisionLWE`, `Cslib.Crypto.PrimeLWE.PrimeSearchLWE`: asymptotic
  prime-modulus decision-LWE and uniform-secret search-LWE assumptions.

## Main results

* `Cslib.Crypto.PrimeLWE.uniform_bind_publicMatrix`: for any fixed secret `s`, uniform `A` and
  uniform error `e` make `[A * s + e | A]` uniform.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix

namespace PrimeLWE
open LWE

/-- Encode a `ZMod q` element. -/
@[expose]
def encZMod (q : ℕ) : ZMod q ↪ List Bool :=
  ⟨fun a => encIntBin (ZMod.cast a),
    encIntBin.injective.comp (Function.LeftInverse.injective ZMod.intCast_zmod_cast)⟩

/-- Encode a `ZMod q` vector. -/
@[expose]
def encZModVec (n q : ℕ) : (Fin n → ZMod q) ↪ List Bool :=
  ⟨fun v => encList (encZMod q) (List.ofFn v), by
    intro u v huv
    have hlist := (encList (encZMod q)).injective huv
    funext i
    have hi := congrArg (fun l : List (ZMod q) => l.getD i.val 0) hlist
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some] at hi
    exact hi⟩

/-- Encode a matrix over `ZMod q`. -/
@[expose]
def encMatrix (n m q : ℕ) : Matrix (Fin n) (Fin m) (ZMod q) ↪ List Bool :=
  ⟨fun M => encList (encList (encZMod q))
      (List.ofFn fun i : Fin n => List.ofFn fun j : Fin m => M i j), by
    intro M N hMN
    have hrows := (encList (encList (encZMod q))).injective hMN
    ext i j
    have hij := congrArg (fun r : List (List (ZMod q)) => (r.getD i.val []).getD j.val 0) hrows
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
      Option.getD_some] at hij
    exact hij⟩

/-- With a uniform matrix `A` and a uniform error `e`, the public matrix `[A * s + e | A]` is
uniform, whatever the secret `s`. -/
theorem uniform_bind_publicMatrix {n m q : ℕ} [Fact (Nat.Prime q)] (s : Fin n → ZMod q) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun e => PMF.pure (publicMatrix A s e)) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) := by
  rw [← LWE.uniformOfFintype_augmentedMatrix]
  congr 1 with A : 1
  relabel_uniform (Equiv.addLeft (A *ᵥ s))

/-- Draw the public matrix `[A * s + e | A]` where `s` is drawn from the error distribution. -/
@[expose]
noncomputable def publicMatrixLawErrorSecret (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) : PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) := do
  let secret ← PMF.pi (fun _ : Fin n => noise)
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let error ← PMF.pi (fun _ : Fin m => noise)
  return publicMatrix publicPart secret error

/-- The prime LWE real ensemble. -/
@[expose]
noncomputable def realEnsemble (n m : ℕ → ℕ) (q : ℕ → ℕ)
    [∀ security, Fact (Nat.Prime (q security))]
    (noise : (security : ℕ) → PMF (ZMod (q security))) (security : ℕ) : PMF (List Bool) :=
  (publicMatrixLaw (n security) (m security) (noise security)).map (encMatrix _ _ _)

/-- The prime LWE real ensemble with error secret. -/
@[expose]
noncomputable def realEnsembleErrorSecret (n m : ℕ → ℕ) (q : ℕ → ℕ)
    [∀ security, Fact (Nat.Prime (q security))]
    (noise : (security : ℕ) → PMF (ZMod (q security))) (security : ℕ) : PMF (List Bool) :=
  (publicMatrixLawErrorSecret (n security) (m security) (q security) (noise security)).map
    (encMatrix _ _ _)

/-- The uniform ensemble for prime modulus. -/
@[expose]
noncomputable def uniformEnsemble (n m : ℕ → ℕ) (q : ℕ → ℕ)
    [∀ security, Fact (Nat.Prime (q security))] (security : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype
    (Matrix (Fin (m security)) (Fin (n security + 1)) (ZMod (q security)))).map (encMatrix _ _ _)

/-- The prime search LWE game. -/
@[expose]
noncomputable def searchGame (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let secret ← PMF.uniformOfFintype (Fin n → ZMod q)
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let error ← PMF.pi (fun _ : Fin m => noise)
  let word := encMatrix _ _ _ (publicMatrix publicPart secret error)
  let guessWord ← ProbComp.eval (adversary word)
  return guessWord = encZModVec n q secret

/-- The prime search LWE game with secret drawn from the error distribution. -/
@[expose]
noncomputable def searchGameErrorSecret (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let secret ← PMF.pi (fun _ : Fin n => noise)
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let error ← PMF.pi (fun _ : Fin m => noise)
  let word := encMatrix _ _ _ (publicMatrix publicPart secret error)
  let guessWord ← ProbComp.eval (adversary word)
  return guessWord = encZModVec n q secret

/-- Asymptotic prime-modulus decision LWE ([Regev2009], Section 2, `A_{s,χ}` and `LWE_{p,χ}`,
p. 15, and Section 4, Lemma 4.1, p. 30, May 2, 2009 author PDF): the encoded real and uniform
matrix ensembles are computationally indistinguishable against uniform strict PPT distinguishers.

Deviations from `[Regev2009]`: restricts the modulus to prime `q κ` (`Fact (Nat.Prime (q κ))`,
matching Lemma 4.2, p. 31), fixes exact sample count `m κ` encoded by `encMatrix`, allows any
noise law `noise κ`, averages advantage over a uniform secret `s : Fin (n κ) → ZMod (q κ)`, and
quantifies over uniform classical strict PPT distinguishers (`ComputationallyIndistinguishable`).
-/
@[expose]
def PrimeDecisionLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (realEnsemble n m q noise) (uniformEnsemble n m q)

/-- Asymptotic prime-modulus search LWE at sample schedule `m`, novel to this library relative to
`[Regev2009]` Section 2 (`A_{s,χ}` and `LWE_{p,χ}`, p. 15, May 2, 2009 author PDF).

Deviations from Regev's definition:
1. Draws the secret `s` uniformly at random from `Fin (n κ) → ZMod (q κ)` instead of quantifying
   over every `s ∈ ℤ_p^n`;
2. Requires every solver's success probability to be `Negligible` rather than ruling out algorithms
   succeeding with probability exponentially close to `1`;
3. Fixes prime modulus `q κ` (`Fact (Nat.Prime (q κ))`), sample count `m κ` (so a single-schedule
   instance only constrains solvers receiving `m κ` samples, whereas Regev's solver draws
   polynomially many samples as needed), arbitrary noise law `noise κ`, and uniform classical
   strict PPT solvers (`IsPPT encBits`).

Relation and plausibility: at a single schedule `m`, `PrimeSearchLWE n m q noise` only rules out
uniform strict PPT solvers using `m κ` samples (with negligible success on a uniform secret), and is
meaningful only when `m κ`, `n κ`, `q κ`, and `noise κ` make secret recovery nondegenerate (for
example, `m κ = 0` holds whenever `n κ` grows even for zero noise, since without samples a uniform
secret is guessed with probability `q κ ^ (-n κ)` while zero-noise `LWE_{p,χ}` is broken by
Gaussian elimination). Quantified over all unary polynomial-time sample schedules `M` (as assumed by
`primeDecisionLWE_of_primeSearchLWE`), the family is stronger than Regev's uniform-PPT §2 definition
for well-posed parameter and noise regimes: it rules out every uniform strict PPT solver using
polynomially many samples with non-negligible success, while random self-reducibility over `s` and
success amplification for the converse are standard in lattice cryptography and not proved in this
library; it is plausible for standard nondegenerate prime-modulus LWE regimes (such as discrete
Gaussian noise with prime `2 ≤ q ≤ poly(n)` `[Regev2009]`). -/
@[expose]
def PrimeSearchLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
    IsPPT encBits adversary →
      Negligible fun κ =>
        Game.succProbability (searchGame (n κ) (m κ) (q κ) (noise κ) (adversary κ))

end PrimeLWE

end Cslib.Crypto
