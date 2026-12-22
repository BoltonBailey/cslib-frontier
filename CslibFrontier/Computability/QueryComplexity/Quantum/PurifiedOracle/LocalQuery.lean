/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalKraus
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.Measurement.Classical

/-!
# XOR queries to a table are local

An XOR gate maps `|s, y⟩` to `|s, y ⊕ f T s⟩`. A decoder sends each query string `s` to
an address `some x` or to `none`. In the first case the answer may depend on `T x`. In
the second case it must be independent of the table. Both cases allow the answer to
depend on `s`.

Projecting the input onto one decoded address restricts the gate to the corresponding
strings. This yields locality on the gate's own `a + b` wires, including for a superposition
of addresses. The proof uses the existing computational basis measurement for the decoder.

## Main definitions

* `Cslib.Quantum.PurifiedOracle.addrProj`: the projector onto the basis strings whose query part
  decodes to a given address.

## Main results

* `Cslib.Quantum.PurifiedOracle.isLocalKraus_xorGate`: an XOR query that reads only the decoded
  address is a local Kraus family.
* `Cslib.Quantum.PurifiedOracle.isLocalKraus_xorGate_decode`: the case of a decoder and an encoder.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix TableRegister

variable {X : Type*} {V : X → Type*} {a b : ℕ}

/-! ### Address projectors -/

section AddrProj

variable [DecidableEq X]

/-- Project onto the computational basis strings whose query bits decode to `o`. -/
noncomputable abbrev addrProj (addr : (Fin a → Bool) → Option X) (o : Option X) :
    Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ :=
  outcomeProjection (fun z => addr (BitString.fstBits z)) o

variable (addr : (Fin a → Bool) → Option X)

/-- On the strings whose query part decodes to `o`, the XOR gate depends on `f` only through its
values there. -/
theorem xorGate_mul_addrProj_eq {f g : (Fin a → Bool) → Fin b → Bool} (o : Option X)
    (h : ∀ s, addr s = o → f s = g s) :
    (xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) * addrProj addr o =
      (xorGate g : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) * addrProj addr o := by
  ext y z
  rw [addrProj, outcomeProjection_eq_diagonal, mul_diagonal, mul_diagonal]
  split_ifs with hz
  · rw [xorGate_apply, xorGate_apply, xorPerm_eq_of_eq (h _ hz)]
  · simp

end AddrProj

/-! ### Locality of XOR queries -/

variable [Fintype X] [DecidableEq X]

/-- An XOR query that reads only the decoded address is local. If `f T s` depends on the table
only through `T x` when `addr s = some x`, and not at all when `addr s = none`, then the XOR gate of
`f T` is a local Kraus family, with the address projectors of `addr`. -/
theorem isLocalKraus_xorGate (addr : (Fin a → Bool) → Option X)
    (f : Table V → (Fin a → Bool) → Fin b → Bool)
    (hf : ∀ s T T', (∀ x, addr s = some x → T x = T' x) → f T s = f T' s) :
    IsLocalKraus (fun (_ : Unit) T => (xorGate (f T) : Matrix (Fin (a + b) → Bool) _ ℂ))
      (addrProj (b := b) addr) where
  complete T := by
    rw [Fintype.sum_unique, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (xorGate (f T)).property
  isHermitian := outcomeProjection_conjTranspose _
  mul_self := outcomeProjection_mul_self _
  sum_eq_one := sum_outcomeProjection _
  local_some _ x T T' hT := xorGate_mul_addrProj_eq addr (some x) fun s hs =>
    hf s T T' fun x' hx' => (Option.some_injective _ (hs.symm.trans hx')) ▸ hT
  local_none _ T T' := xorGate_mul_addrProj_eq addr none fun s hs =>
    hf s T T' fun x' hx' => by rw [hs] at hx'; cases hx'

/-- An XOR query through a decoder and an encoder is local: if `f T s` is `enc x (T x)` when
`dec s = some x`, and `d s` when `dec s = none`, the XOR gate of `f T` is a local Kraus family, with
the address projectors of `dec`. -/
theorem isLocalKraus_xorGate_decode (dec : (Fin a → Bool) → Option X)
    (enc : (x : X) → V x → Fin b → Bool) (d : (Fin a → Bool) → Fin b → Bool)
    (f : Table V → (Fin a → Bool) → Fin b → Bool)
    (hf : ∀ T s, f T s = match dec s with
      | some x => enc x (T x)
      | none => d s) :
    IsLocalKraus (fun (_ : Unit) T => (xorGate (f T) : Matrix (Fin (a + b) → Bool) _ ℂ))
      (addrProj (b := b) dec) :=
  isLocalKraus_xorGate dec f fun s T T' h => by
    rw [hf, hf]
    cases hs : dec s with
    | none => rfl
    | some x => simp only [h x hs]

end Cslib.Quantum.PurifiedOracle
