/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Defs

/-!
# Coefficient ring maps for negacyclic rings

Lifts a ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic.mapPoly f : Negacyclic R d →+* Negacyclic S d`, together with its specialization
`Negacyclic.castPoly` reducing integer negacyclic polynomials modulo `q`.

## Main definitions

* `Cslib.Negacyclic.mapPoly`: coefficientwise ring homomorphism `Negacyclic R d →+* Negacyclic S d`.
* `Cslib.Negacyclic.mapPolyEquiv`: coefficientwise ring isomorphism
  `Negacyclic R d ≃+* Negacyclic S d` induced by `R ≃+* S`.
* `Cslib.Negacyclic.prodRingEquiv`: distribution of `Negacyclic` over a product ring `A × B`,
  `Negacyclic (A × B) d ≃+* Negacyclic A d × Negacyclic B d`.
* `Cslib.Negacyclic.piRingEquiv`: distribution of `Negacyclic` over an indexed product ring
  `∀ i, R i`, `Negacyclic (∀ i, R i) d ≃+* ∀ i, Negacyclic (R i) d`.
* `Cslib.Negacyclic.castPoly`: coefficientwise reduction modulo `q`,
  `Negacyclic ℤ d →+* Negacyclic (ZMod q) d`.

## Main results

* `Cslib.Negacyclic.coeffs_mapPoly`, `Cslib.Negacyclic.coeffs_piRingEquiv`,
  `Cslib.Negacyclic.mapPoly_smul`: coefficient extraction and scalar compatibility.
-/

@[expose] public section

namespace Cslib.Negacyclic

/-- Lift a coefficient ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic R d →+* Negacyclic S d`. -/
def mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (f : R →+* S) :
    Negacyclic R d →+* Negacyclic S d where
  toFun p := Negacyclic.ofCoeffs (f ∘ p.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' p q := by
    ext i
    simpa only [Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_mul] using
      congrFun (map_negacyclicMul f p.coeffs q.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp

@[simp] theorem coeffs_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (p : Negacyclic R d) (i : Fin d) :
    (mapPoly f p).coeffs i = f (p.coeffs i) := rfl

/-- Coefficientwise reduction of an integer negacyclic polynomial modulo `q`. -/
abbrev castPoly {d q : ℕ} : Negacyclic ℤ d →+* Negacyclic (ZMod q) d :=
  mapPoly (Int.castRingHom (ZMod q))

/-- `mapPoly f` intertwines scalar multiplication in `R` and `S`. -/
theorem mapPoly_smul {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (r : R) (p : Negacyclic R d) :
    mapPoly f (r • p) = f r • mapPoly f p := by
  ext i
  simp

/-- Functoriality of `Cslib.Negacyclic` along any ring isomorphism `R ≃+* S`. -/
def mapPolyEquiv {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (e : R ≃+* S) :
    Negacyclic R d ≃+* Negacyclic S d :=
  { mapPoly e.toRingHom with
    invFun := mapPoly e.symm.toRingHom
    left_inv := fun a => by
      ext i
      exact e.symm_apply_apply (a.coeffs i)
    right_inv := fun b => by
      ext i
      exact e.apply_symm_apply (b.coeffs i) }

@[simp] theorem coeffs_mapPolyEquiv {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (e : R ≃+* S) (p : Negacyclic R d) (i : Fin d) :
    (mapPolyEquiv e p).coeffs i = e (p.coeffs i) := rfl

/-- Distribution of `Cslib.Negacyclic` over a product ring `A × B`. -/
def prodRingEquiv (A B : Type*) [CommRing A] [CommRing B] (d : ℕ) :
    Negacyclic (A × B) d ≃+* Negacyclic A d × Negacyclic B d :=
  { RingHom.prod (mapPoly (RingHom.fst A B)) (mapPoly (RingHom.snd A B)) with
    invFun := fun p => Negacyclic.ofCoeffs (fun i => (p.1.coeffs i, p.2.coeffs i))
    left_inv := fun x => by
      ext i
      · rfl
      · rfl
    right_inv := fun p => by
      ext i
      · rfl
      · rfl }

/-- Distribution of `Cslib.Negacyclic` over an indexed product ring `∀ i, R i`. -/
def piRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (d : ℕ) :
    Negacyclic (∀ i, R i) d ≃+* ∀ i, Negacyclic (R i) d where
  toFun a i := Negacyclic.ofCoeffs fun k => a.coeffs k i
  invFun f := Negacyclic.ofCoeffs fun k i => (f i).coeffs k
  left_inv _ := by ext k i; rfl
  right_inv _ := funext fun _ => by ext k; rfl
  map_mul' a b := funext fun i => by
    ext k
    simp only [Pi.mul_apply, Negacyclic.coeffs_mul]
    exact congrFun (map_negacyclicMul (Pi.evalRingHom R i) a.coeffs b.coeffs) k
  map_add' _ _ := funext fun _ => by ext k; rfl

@[simp] theorem coeffs_piRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] {d : ℕ}
    (a : Negacyclic (∀ i, R i) d) (i : ι) (k : Fin d) :
    (piRingEquiv R d a i).coeffs k = a.coeffs k i := rfl

end Cslib.Negacyclic
