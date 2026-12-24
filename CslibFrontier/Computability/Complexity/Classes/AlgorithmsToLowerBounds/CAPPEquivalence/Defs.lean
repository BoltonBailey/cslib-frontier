/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Nondeterministic white-box `CAPP` definitions with sublinear non-uniform advice

Defines `NondetCAPPInput`, its canonical binary-tape encoding `encNondetCAPPInput`, and the
infinitely-often subexponential nondeterministic `±1/12`-`CAPP` predicates with sublinear
non-uniform advice (`HasIOSubexpNondetCAPPAt`, `HasIOSubexpNondetCAPPForPPoly`,
`HasIOSubexpNondetCAPPForNC`, `HasIOSubexpNondetCAPPForTC0`) for polynomial-size De Morgan
circuits, `NCᵏ` De Morgan circuits, and polynomial-fan-in unweighted-majority `TC⁰` circuits
([ImpagliazzoKabanetsWigderson2002]; [Williams2016]).

In `HasIOSubexpNondetCAPPAt`, for every `r ≥ 1`, the verifier runs in time `O(2^{⌊m^{1/r}⌋})` on
witnesses of length `≤ 2^{⌊m^{1/r}⌋}` with `≤ ⌊m^{1/r}⌋` bits of non-uniform advice (`α m`, not
required to be computable) and `±1/12` additive error, choosing `(V, α)` and the infinitely-often
arity set (`∃ᶠ m in atTop`) per `(d, r)` (or per `(d, c_d, r)` / `(d, Δ, r)` in the class-level
wrappers).
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Structured input `(arity, advice, circuit, witness)` for a nondeterministic white-box `CAPP`
verifier over circuit signature `σ`. -/
structure NondetCAPPInput (σ : Signature) where
  /-- Input arity `m` of the target circuit (encoded in unary). -/
  arity : ℕ
  /-- Sublinear advice bit string `α m` (encoded as raw bits). -/
  advice : List Bool
  /-- Target single-output circuit over `σ` (arity in unary, gates with binary wire indices). -/
  circuit : Σ n, Circuit σ n 1
  /-- Nondeterministic witness bit string `π` (encoded as raw bits). -/
  witness : List Bool

/-- Binary-tape encoding of `NondetCAPPInput σ`: unary `arity`, raw `advice`, canonical circuit
encoding `Circuit.encCircuit encOp 1`, and raw `witness`. -/
enc_structure encNondetCAPPInput (σ : Signature) (encOp : σ.Op ↪ List Bool) :
    NondetCAPPInput σ where
  arity : encUnary,
  advice : encBits,
  circuit : (Circuit.encCircuit encOp 1),
  witness : encBits

/-- **Infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with sublinear non-uniform
advice** ([ImpagliazzoKabanetsWigderson2002]; [Williams2016]): for a family of admitted
single-output circuits `P_adm` over `(σ, I, encOp)`, for every root `r ≥ 1` there exist a
deterministic verifier `V` computing `Option ℚ` with explicit time and space bounds, and
non-uniform advice `α : ℕ → List Bool` (not required to be computable) with
`|α m| ≤ Nat.nthRoot r m` (`≤ ⌊m^{1/r}⌋`), such that at infinitely many input arities `m`, every
admitted `m`-input circuit `c` has some witness `π` of length `≤ 2 ^ Nat.nthRoot r m` with
`(V ⟨m, α m, ⟨m, c⟩, π⟩).isSome`, and every witness `π` of length `≤ 2 ^ Nat.nthRoot r m` has time
budget at most `C₀ * 2 ^ Nat.nthRoot r m + C₀` (`O(2^{⌊m^{1/r}⌋})`) and (when returning `some μ`)
satisfies `|μ - c.satCount I / 2 ^ m| ≤ 1 / 12` (`±1/12` additive error). Both `(V, α)` and the
`∃ᶠ m` arity set may depend on `r` (and on the outer circuit-bound parameters in the class-level
wrappers), and estimates may depend on the successful witness and need not lie in `[0, 1]`. -/
@[expose] def HasIOSubexpNondetCAPPAt {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ (V : NondetCAPPInput σ → Option ℚ)
      (T S : NondetCAPPInput σ → ℕ)
      (α : ℕ → List Bool) (C₀ : ℕ),
      ComputableInOWithOutput V (encNondetCAPPInput σ encOp) (encOption encRat) T S ∧
      (∀ m, (α m).length ≤ Nat.nthRoot r m) ∧
      ∃ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧
          (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
        (∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
          T ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
          ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ →
            |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12)

/-- Infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with non-uniform advice for
polynomial-size De Morgan circuits (`Boolean.signature`, `c.size ≤ (m + 1) ^ d`): for every size
exponent `d` and every `r ≥ 1`, time `O(2^{⌊m^{1/r}⌋})` with `≤ ⌊m^{1/r}⌋` bits of non-uniform
advice and `±1/12` additive error (choosing `(V, α)` and `∃ᶠ m` per `(d, r)`). -/
@[expose] def HasIOSubexpNondetCAPPForPPoly : Prop :=
  ∀ d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d

/-- Infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with non-uniform advice for
`NCᵏ` De Morgan circuits (`c.size ≤ (m + 1) ^ d` and `c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k`): for
every `(d, c_d)` and every `r ≥ 1`, time `O(2^{⌊m^{1/r}⌋})` with `≤ ⌊m^{1/r}⌋` bits of non-uniform
advice and `±1/12` additive error (choosing `(V, α)` and `∃ᶠ m` per `(d, c_d, r)`). -/
@[expose] def HasIOSubexpNondetCAPPForNC (k : ℕ) : Prop :=
  ∀ d c_d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k

/-- Infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with non-uniform advice for
polynomial-fan-in unweighted-majority `TC⁰` circuits (constant depth `≤ Δ`, polynomial gate count
`≤ (m + 1) ^ d`, and polynomial per-gate fan-in `≤ (m + 1) ^ d` over `Unbounded.extSignature` with
`Unbounded.extInterpretation majority`): for every `(d, Δ)` and every `r ≥ 1`, time
`O(2^{⌊m^{1/r}⌋})` with `≤ ⌊m^{1/r}⌋` bits of non-uniform advice and `±1/12` additive error
(choosing `(V, α)` and `∃ᶠ m` per `(d, Δ, r)`). -/
@[expose] def HasIOSubexpNondetCAPPForTC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpNondetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

end Cslib.Complexity
