/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BitBlast
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Boolean circuits for encoded bounded-arity computations

A carrier with a left-invertible fixed-width encoding admits Boolean circuit simulation of any
circuit whose operations have at most two arguments. Inputs and outputs are packed in
wire-major order. The circuit has free Boolean input wires; correctness is required on valid
encoded carrier inputs. Malformed codes are not assigned source semantics.

The construction lifts the source operations to whole bit strings, simulates that interpretation
in the full binary basis, and bit-blasts with the identity encoding. Carrier homomorphisms
supply correctness on the original carrier. This avoids an extra per-input decoding budget.

This module provides an intermediate helper for
`CslibFrontier.Computability.Circuit.Boolean.FiniteSimulation`, which instantiates the encoding
with `BitString.fintypeEncoding` to establish the arithmetic-to-Boolean direction of
[Arora–Barak, web draft 2007-01-08, Chapter 14 Exercise 1,
printed p. 265/PDF p. 281][AroraBarak07] without a caller-supplied encoding hypothesis.

## Main declarations

* `Cslib.Circuits.Circuit.exists_encoded_boolean`: intermediate helper constructing a Boolean
  simulation on valid encoded inputs from a caller-supplied left-invertible encoding.
-/

public section

universe v

namespace Cslib.Circuits

variable {F : Type*} {w : ℕ}

private def encodedInterpretation {σ : Signature.{v}} (I : Interpretation σ F)
    (enc : F → BitString w) (decode : BitString w → F) : Interpretation σ (BitString w) :=
  fun op input => enc (I op (decode ∘ input))

/-- Intermediate helper for `Cslib.Circuits.Circuit.exists_finite_boolean` (not the
finite-carrier simulation result itself): given a caller-supplied `w`-bit encoding `enc` and left
inverse `decode`, a circuit whose operations have arity at most two has a Boolean circuit on free
input bits. All encoded outputs are preserved on valid encoded inputs; constants count as gates,
wires are free, and no additive input-size overhead is charged. -/
theorem Circuit.exists_encoded_boolean {σ : Signature.{v}} (I : Interpretation σ F)
    (hArity : ∀ op, σ.Arity op ≤ 2) (enc : F → BitString w) (decode : BitString w → F)
    (hdecode : Function.LeftInverse decode enc) {N M : ℕ} (c : Circuit σ N M) :
    ∃ b : Circuit Boolean.signature (N * w) (M * w),
      b.size ≤ c.size * bitBlastCost w ∧
        ∀ x, b.eval Boolean.interpretation (BitString.blocksEquiv.symm (enc ∘ x)) =
          BitString.blocksEquiv.symm (enc ∘ c.eval I x) := by
  let J := encodedInterpretation I enc decode
  let hom : Homomorphism I J :=
    ⟨enc, fun op input => congrArg (fun v => enc (I op v))
      (funext fun a => (hdecode (input a)).symm)⟩
  obtain ⟨d, hd, hsize⟩ := c.exists_simulation_le (fullInterpretation_simulatesWithCost J hArity)
  have hle : d.size ≤ c.size := by simpa using hsize
  let φ : Fin N → (Fin (N * w) → Bool) → BitString w :=
    fun i y j => y (finProdFinEquiv (i, j))
  have hbits : ∀ i j, bitsOf (_root_.id : BitString w → BitString w) (φ i) j ∈ inputs (N * w) :=
    fun i j => ⟨finProdFinEquiv (i, j), rfl⟩
  have hs := Synthesis.bitBlast (_root_.id : BitString w → BitString w)
    _root_.id (fun _ => rfl) d φ hbits
  let output : Fin (M * w) → BooleanFunction (N * w) := fun k =>
    bitsOf (_root_.id : BitString w → BitString w)
      (fun y => d.eval fullInterpretation (fun i => φ i y) (finProdFinEquiv.symm k).1)
      (finProdFinEquiv.symm k).2
  obtain ⟨b, hb, hbsize⟩ :=
    (hs.mono Set.Subset.rfl (Set.range_subset_iff.mpr fun k => ⟨finProdFinEquiv.symm k, rfl⟩)
      le_rfl).exists_circuit_outputs
  refine ⟨b, hbsize.trans (Nat.mul_le_mul_right _ hle), fun x => ?_⟩
  rw [hb]
  ext k
  simpa only [output, bitsOf, id_eq, φ, BitString.blocksEquiv_symm_apply,
    Equiv.symm_apply_apply, hd, hom] using
    congrArg (fun f => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (c.map_eval hom x).symm

end Cslib.Circuits
