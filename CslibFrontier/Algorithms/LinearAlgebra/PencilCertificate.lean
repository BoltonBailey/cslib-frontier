/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Certificates for a linear relation on the solutions of linear equations

Let `P z + r = 0` be linear equations in `N` unknowns, and read two families of signals off a
solution `z`: the free signals `Fr z` and the dependent signals `Gr z`. The dependent signals are
an affine function `g = Gr y₀ + M f` of the free ones on the solutions when there are

* a solution `y₀` with zero free signals,
* solutions `dirs` of the homogeneous equations whose free signals are the unit vectors (as the
  columns of `dirs`: `P dirs = 0`, `Fr dirs = 1`), and
* multipliers `dual` combining the equations into the relation: `dual P = Gr - M Fr`.

`Cslib.LinearAlgebra.exists_mulVec_eq_iff_of_cert` proves this over any ring; the solutions need
not be unique (the kernel of `P` may be larger than the number of free signals), and `P` need not
be square. The homogeneous case (`r = 0`, `y₀ = 0`) with `dirs` and `dual` bundled is
`Cslib.LinearAlgebra.PencilCert`, whose checks are decidable over a ring with decidable equality,
so the kernel decides them over the rationals or the Gaussian rationals. Its name comes from its
use on the pencil `s E - F` of modified nodal equations in
`CslibFrontier.Languages.Electrical.NetlistScattering`; the affine form is the soundness argument
of `Netlist.PortCert` in `CslibFrontier.Languages.Electrical.Port`.

## Main definitions

* `Cslib.LinearAlgebra.PencilCert`, `Cslib.LinearAlgebra.PencilCert.Valid`.

## Main results

* `Cslib.LinearAlgebra.exists_mulVec_eq_iff_of_cert`, `Cslib.LinearAlgebra.PencilCert.exists_iff`.

The argument is elementary linear algebra and does not follow a source.
-/

public section

open Matrix

namespace Cslib.LinearAlgebra

variable {K : Type*} [Ring K] {m N n : ℕ}

/-- **Soundness of a certificate for an affine relation.** If `y₀` solves `P z + r = 0` with zero
free signals, the columns of `dirs` solve `P z = 0` with unit free signals, and
`dual · P = Gr - M · Fr`, then on the solutions of `P z + r = 0` the pairs of free and dependent
signals `(Fr z, Gr z)` are exactly the pairs `(f, Gr y₀ + M f)`. -/
theorem exists_mulVec_eq_iff_of_cert {P : Matrix (Fin m) (Fin N) K} {r : Fin m → K}
    {y₀ : Fin N → K} {Fr Gr : Matrix (Fin n) (Fin N) K} {dirs : Matrix (Fin N) (Fin n) K}
    {dual : Matrix (Fin n) (Fin m) K} {M : Matrix (Fin n) (Fin n) K}
    (h0 : P *ᵥ y₀ + r = 0) (h1 : Fr *ᵥ y₀ = 0) (h2 : P * dirs = 0) (h3 : Fr * dirs = 1)
    (h4 : dual * P = Gr - M * Fr) (f g : Fin n → K) :
    (∃ z, P *ᵥ z + r = 0 ∧ Fr *ᵥ z = f ∧ Gr *ᵥ z = g) ↔ g = Gr *ᵥ y₀ + M *ᵥ f := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    have e : (dual * P) *ᵥ z = (dual * P) *ᵥ y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, eq_neg_of_add_eq_zero_left hz,
        eq_neg_of_add_eq_zero_left h0]
    rw [h4, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_zero,
      sub_zero] at e
    rw [← e, sub_add_cancel]
  · rintro rfl
    have hGD : Gr * dirs = M := by
      have := congrArg (· * dirs) h4
      simp only [Matrix.mul_assoc, h2, Matrix.mul_zero, Matrix.sub_mul, h3,
        Matrix.mul_one] at this
      exact sub_eq_zero.1 this.symm
    refine ⟨y₀ + dirs *ᵥ f, ?_, ?_, ?_⟩
    · rw [mulVec_add, mulVec_mulVec, h2, zero_mulVec, add_zero, h0]
    · rw [mulVec_add, h1, mulVec_mulVec, h3, one_mulVec, zero_add]
    · rw [mulVec_add, mulVec_mulVec, hGD]

/-- A **pencil certificate** for a matrix `M` relating free signals `Fr z` to dependent
signals `Gr z` on the kernel of a matrix `P`: solutions `dirs` of `P z = 0` whose free signals are
the unit vectors, and multipliers `dual` combining the rows of `P` into `Gr - M Fr`. -/
structure PencilCert (K : Type*) (m N n : ℕ) where
  /-- One solution of `P z = 0` per unit free signal, as columns. -/
  dirs : Matrix (Fin N) (Fin n) K
  /-- The rows combining the equations into the relation. -/
  dual : Matrix (Fin n) (Fin m) K

namespace PencilCert

/-- The checks of a pencil certificate for `P`, `Fr`, `Gr` and `M`: `P · dirs = 0`,
`Fr · dirs = 1` and `dual · P = Gr - M · Fr`. -/
@[expose] def Valid (cert : PencilCert K m N n) (P : Matrix (Fin m) (Fin N) K)
    (Fr Gr : Matrix (Fin n) (Fin N) K) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  P * cert.dirs = 0 ∧ Fr * cert.dirs = 1 ∧ cert.dual * P = Gr - M * Fr

instance [DecidableEq K] (cert : PencilCert K m N n) (P : Matrix (Fin m) (Fin N) K)
    (Fr Gr : Matrix (Fin n) (Fin N) K) (M : Matrix (Fin n) (Fin n) K) :
    Decidable (cert.Valid P Fr Gr M) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Soundness of a pencil certificate**: on the kernel of `P`, the pairs of free and dependent
signals are exactly the pairs `(f, M f)`. -/
theorem exists_iff {cert : PencilCert K m N n} {P : Matrix (Fin m) (Fin N) K}
    {Fr Gr : Matrix (Fin n) (Fin N) K} {M : Matrix (Fin n) (Fin n) K}
    (h : cert.Valid P Fr Gr M) (f g : Fin n → K) :
    (∃ z, P *ᵥ z = 0 ∧ Fr *ᵥ z = f ∧ Gr *ᵥ z = g) ↔ g = M *ᵥ f := by
  have := exists_mulVec_eq_iff_of_cert (r := 0) (y₀ := 0) (by simp) (mulVec_zero Fr) h.1 h.2.1
    h.2.2 f g
  simpa only [add_zero, mulVec_zero, zero_add] using this

/-- The image of a certificate under a ring homomorphism. -/
def map {L : Type*} [Ring L] (cert : PencilCert K m N n) (f : K →+* L) : PencilCert L m N n :=
  ⟨cert.dirs.map f, cert.dual.map f⟩

/-- A valid certificate stays valid under a ring homomorphism. -/
theorem Valid.map {L : Type*} [Ring L] {cert : PencilCert K m N n}
    {P : Matrix (Fin m) (Fin N) K} {Fr Gr : Matrix (Fin n) (Fin N) K}
    {M : Matrix (Fin n) (Fin n) K} (h : cert.Valid P Fr Gr M) (f : K →+* L) :
    (cert.map f).Valid (P.map f) (Fr.map f) (Gr.map f) (M.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PencilCert.map, ← Matrix.map_mul]
  · rw [h1, Matrix.map_zero _ (map_zero f)]
  · rw [h2, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [h3, Matrix.map_sub f (map_sub f)]

end PencilCert

end Cslib.LinearAlgebra
