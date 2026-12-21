/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Finite.Basic

/-!
# Full-rank-difference (FRD) tag encoding over `ZMod (2 ^ w)`

This module formalizes the unit-difference (often called full-rank-difference, FRD, in the
prime-field literature) tag-encoding map over the power-of-two ring `ZMod (2 ^ w)` for
`CslibFrontier.Crypto.Computational.LWE.Trapdoor` (tracked for the Micciancio–Peikert CCA scheme
in #13172). In [MicciancioPeikert2012] (numbering following the IACR ePrint 2011/501 full
version), Section 6.1 (p. 30, citing Desmedt–Frankel 1994 and Fehr 1998) constructs the
companion-matrix ring homomorphism `h : ℤ_q[x] / (f(x)) → ℤ_q^{n × n}` and its unit criterion
modulo every prime divisor of `q`, and Section 6.3 (p. 35) defines the unit-differences tag subset
`U` directly for prime powers `q = p ^ e`; this module specializes that construction to
`p = 2, q = 2 ^ w` via the lifted companion matrix of `f`.

Given a polynomial `f : (ZMod 2)[X]` of degree `n`, a tag `u : Fin n → ZMod 2` is encoded as
`frdMatrix w f u = ∑ i, (u i).val • C ^ i`, where `C` is the companion matrix of `f` in the power
basis of `AdjoinRoot f` lifted entrywise to `ZMod (2 ^ w)`.

Distinct tags have invertible differences `frdMatrix w f u - frdMatrix w f v` whenever `f` is
irreducible of degree `n` (`frdMatrix_sub_isUnit`): at `w = 0`, `ZMod 1` is subsingleton; for
`1 ≤ w`, reducing modulo `2` maps the difference to a nonzero element of the field
`𝔽₂[X] / (f)`, whose determinant is nonzero in `𝔽₂`, and a matrix over `ZMod (2 ^ w)` is a unit
iff its determinant reduces to a unit modulo `2`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.frdMatrix`: full-rank-difference matrix encoding of
  `u : Fin n → ZMod 2`.
* `Cslib.Crypto.LWE.Trapdoor.henselStep`: quadratic Newton–Hensel matrix inversion step
  `Y ↦ Y * (2 - H * Y)` over `ZMod (2 ^ w)`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.leftMulMatrix_adjoinRoot_root`: companion-matrix formula for left
  multiplication by `AdjoinRoot.root f` over any commutative ring.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_zero`: the zero tag maps to the zero matrix.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_eq_sum_pow`: explicit companion-matrix power sum for
  `frdMatrix w f u` when `f.natDegree = n`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_isUnit`: distinct tags map to matrices with invertible
  difference over `ZMod (2 ^ w)` (`f` irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_isUnit`: nonzero tags map to invertible matrices.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_mul_pow_two_sub_two_mod2`: Fermat inverse
  `A * A ^ (2 ^ n - 2) = 1` over `ZMod 2` for distinct FRD tags.
* `Cslib.Crypto.LWE.Trapdoor.mul_henselStep_iterate_eq_one`: `w` Hensel steps lift any mod-2
  right inverse to an exact right inverse over `ZMod (2 ^ w)`.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 6.1 and 6.3 (pp. 30 and 35 in IACR ePrint 2011/501).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Polynomial

private noncomputable def companionMod2 (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  if h : f.Monic ∧ f.natDegree = n then
    Matrix.reindex (finCongr h.2) (finCongr h.2)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h.1).basis (AdjoinRoot.root f))
  else 0

private def liftMod2 (w : ℕ) (x : ZMod 2) : ZMod (2 ^ w) := (x.val : ZMod (2 ^ w))

private noncomputable def companionLift (w : ℕ) (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  (companionMod2 f n).map (liftMod2 w)

/-- The full-rank-difference encoding of a tag `u : Fin n → ZMod 2` over `ZMod (2 ^ w)`:
`∑ i, (u i).val • C ^ i`, where `C` is the lifted companion matrix of `f`. -/
noncomputable def frdMatrix (w : ℕ) (f : (ZMod 2)[X]) {n : ℕ} (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  ∑ i : Fin n, liftMod2 w (u i) • companionLift w f n ^ (i : ℕ)

section Theorems

variable {w n : ℕ} {f : (ZMod 2)[X]}

private noncomputable def companionHom (hf : f.Monic) (hn : f.natDegree = n) :
    AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (finCongr hn)).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis)

private theorem monic_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic :=
  (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (leadingCoeff_ne_zero.2 hf)

/-- Left multiplication by `AdjoinRoot.root f` in `AdjoinRoot.powerBasis' hf` is the companion
matrix of `f` over any commutative ring `R`. -/
theorem leftMulMatrix_adjoinRoot_root {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f) =
      Matrix.of fun i j : Fin (AdjoinRoot.powerBasis' hf).dim =>
        if j.val + 1 = (AdjoinRoot.powerBasis' hf).dim then -f.coeff i.val
        else if i.val = j.val + 1 then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hmin := eq_of_monic_of_dvd_of_natDegree_le hf (AdjoinRoot.powerBasis' hf).minpolyGen_monic
    (AdjoinRoot.mk_eq_zero.mp (by
      simpa only [AdjoinRoot.powerBasis'_gen, AdjoinRoot.aeval_eq] using
        (AdjoinRoot.powerBasis' hf).aeval_minpolyGen))
    (AdjoinRoot.powerBasis' hf).natDegree_minpolyGen.le
  simpa only [AdjoinRoot.powerBasis'_gen, hmin] using (AdjoinRoot.powerBasis' hf).leftMulMatrix

/-- Explicit companion-matrix power sum for `frdMatrix w f u` when `f.natDegree = n`. -/
theorem frdMatrix_eq_sum_pow (hn : f.natDegree = n) (u : Fin n → ZMod 2) :
    frdMatrix w f u =
      ∑ i : Fin n, ((u i).val : ZMod (2 ^ w)) •
        (Matrix.of fun r c : Fin n =>
          if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
          else if r.val = c.val + 1 then 1 else 0) ^ (i : ℕ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Subsingleton.elim _ _
  have hf : f.Monic := monic_of_ne_zero fun h => hn0 (by rw [← hn, h, natDegree_zero])
  subst hn
  refine Finset.sum_congr rfl fun i _ => congrArg (liftMod2 w (u i) • · ^ (i : ℕ)) ?_
  ext r c
  rw [companionLift, companionMod2, dite_eq_left (⟨hf, rfl⟩ : f.Monic ∧ f.natDegree = f.natDegree)]
  change liftMod2 w (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f)
    ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩) = _
  rw [leftMulMatrix_adjoinRoot_root hf]
  simp only [Matrix.of_apply, AdjoinRoot.powerBasis'_dim, CharTwo.neg_eq]
  split_ifs <;> simp [liftMod2, ZMod.val_one]

/-- The zero tag is encoded by the zero matrix. -/
@[simp] theorem frdMatrix_zero : frdMatrix w f (0 : Fin n → ZMod 2) = 0 := by
  simp [frdMatrix, liftMod2]

private theorem sum_smul_root_pow_ne_zero (hf : f.Monic) {c : Fin f.natDegree → ZMod 2}
    (hc : c ≠ 0) :
    ∑ i : Fin f.natDegree, c i • AdjoinRoot.root f ^ (i : ℕ) ≠ 0 :=
  fun h => hc <| funext <| Fintype.linearIndependent_iff.mp
    (AdjoinRoot.powerBasis' hf).basis.linearIndependent c <| by
      simp_rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow]
      exact h

private theorem map_frdMatrix_sub_eq_companionHom {f : (ZMod 2)[X]} (hf : f.Monic)
    (hw : 1 ≤ w) (u v : Fin f.natDegree → ZMod 2) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (frdMatrix w f u - frdMatrix w f v) =
      companionHom hf rfl (∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)) := by
  have hC : (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
      (companionLift w f f.natDegree) = companionHom hf rfl (AdjoinRoot.root f) := by
    ext i j
    change ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
      (liftMod2 w (companionMod2 f f.natDegree i j)) = _
    simp only [companionMod2, hf, and_self, ↓reduceDIte, liftMod2, map_natCast,
      ZMod.natCast_zmod_val]
    rfl
  simp only [frdMatrix, liftMod2, Nat.cast_smul_eq_nsmul, map_sub, map_sum, map_nsmul, map_pow,
    hC, ← Finset.sum_sub_distrib, map_smul, Pi.sub_apply, sub_smul]
  simp only [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]

/-- Unit-difference (FRD) property ([MicciancioPeikert2012], Sections 6.1 and 6.3, pp. 30 and 35
in IACR ePrint 2011/501, specialized to `q = 2 ^ w`): distinct tags `u ≠ v` have encodings with
invertible difference over `ZMod (2 ^ w)` whenever `f` is irreducible over `ZMod 2` of degree `n`.
-/
theorem frdMatrix_sub_isUnit (hirr : Irreducible f) (hn : f.natDegree = n)
    {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    IsUnit (frdMatrix w f u - frdMatrix w f v) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have : Subsingleton (ZMod (2 ^ 0)) := pow_zero 2 ▸ inferInstance
    exact isUnit_of_subsingleton _
  subst hn
  have hf := monic_of_ne_zero hirr.ne_zero
  have := Fact.mk hirr
  rw [Matrix.isUnit_iff_isUnit_det, ← ZMod.natCast_zmod_val (Matrix.det _),
    ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.pos_of_ne_zero hw0),
    ← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (dvd_pow_self 2 hw0) (ZMod 2)),
    ZMod.natCast_zmod_val, RingHom.map_det, ← ne_eq, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, map_frdMatrix_sub_eq_companionHom hf (Nat.pos_of_ne_zero hw0)]
  exact (isUnit_iff_ne_zero.mpr (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv))).map _

/-- A nonzero tag `u ≠ 0` has an invertible FRD encoding over `ZMod (2 ^ w)`. -/
theorem frdMatrix_isUnit (hirr : Irreducible f) (hn : f.natDegree = n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) : IsUnit (frdMatrix w f u) := by
  simpa [frdMatrix_zero] using frdMatrix_sub_isUnit hirr hn hu

/-- Over `ZMod 2`, the mod-2 reduction `A` of any distinct-tag FRD difference satisfies Fermat's
inverse identity `A * A ^ (2 ^ n - 2) = 1` whenever `f` is irreducible of degree `n`. -/
theorem frdMatrix_sub_mul_pow_two_sub_two_mod2 (hirr : Irreducible f) (hn : f.natDegree = n)
    (hw : 1 ≤ w) {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    let φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
    let A := φ.mapMatrix (frdMatrix w f u - frdMatrix w f v)
    A * A ^ (2 ^ n - 2) = 1 := by
  subst hn
  have hf := monic_of_ne_zero hirr.ne_zero
  have := Fact.mk hirr
  let _ := Fintype.ofEquiv _ (AdjoinRoot.powerBasis' hf).basis.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot f) = 2 ^ f.natDegree := by
    simp [Fintype.card_congr (AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv]
  have hpow2 : 2 ≤ 2 ^ f.natDegree := Nat.le_self_pow hirr.natDegree_pos.ne' 2
  simp only [map_frdMatrix_sub_eq_companionHom hf hw, ← map_pow, ← map_mul, ← pow_succ',
    show 2 ^ f.natDegree - 2 + 1 = Fintype.card (AdjoinRoot f) - 1 by omega,
    FiniteField.pow_card_sub_one_eq_one _ (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv)),
    map_one]

/-- One quadratic Newton–Hensel matrix inversion step `Y ↦ Y * (2 - H * Y)` over `ZMod (2 ^ w)`. -/
@[expose] def henselStep (H Y : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  Y * (2 - H * Y)

private theorem one_sub_mul_henselStep_iterate (H Y₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (k : ℕ) :
    1 - H * (henselStep H)^[k] Y₀ = (1 - H * Y₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
    simp only [henselStep, sq, mul_sub, sub_mul, mul_two, mul_add, mul_one, one_mul, mul_assoc]
    abel

/-- Quadratic Hensel lifting over `ZMod (2 ^ w)`: if `H * Y₀ ≡ 1 (mod 2)` (vacuous when `w = 0`),
then `w` iterations of `henselStep H` produce an exact right inverse `H * Y_w = 1` over
`ZMod (2 ^ w)`. -/
theorem mul_henselStep_iterate_eq_one (H Y₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (hmod2 : ∀ hw : 1 ≤ w,
      (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix (H * Y₀) = 1) :
    H * (henselStep H)^[w] Y₀ = 1 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have : Subsingleton (ZMod (2 ^ 0)) := pow_zero 2 ▸ inferInstance
    exact Subsingleton.elim _ _
  have hE : (ZMod.castHom (dvd_pow_self 2 hw0) (ZMod 2)).mapMatrix (1 - H * Y₀) = 0 := by
    rw [map_sub, map_one, hmod2 (Nat.pos_of_ne_zero hw0), sub_self]
  have hEeq : 1 - H * Y₀ = (2 : ZMod (2 ^ w)) •
      Matrix.of fun i j => ((((1 - H * Y₀) i j).val / 2 : ℕ) : ZMod (2 ^ w)) := by
    ext i j
    have hval : 2 ∣ ((1 - H * Y₀) i j).val := (ZMod.natCast_eq_zero_iff _ 2).mp <| by
      simpa [RingHom.mapMatrix_apply] using congrFun (congrFun hE i) j
    simpa using congrArg (Nat.cast (R := ZMod (2 ^ w))) (Nat.mul_div_cancel' hval).symm
  refine (sub_eq_zero.mp ?_).symm
  rw [one_sub_mul_henselStep_iterate, hEeq, smul_pow,
    show (2 : ZMod (2 ^ w)) ^ (2 ^ w) = 0 by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 Nat.lt_two_pow_self.le),
    zero_smul]

end Theorems

end Cslib.Crypto.LWE.Trapdoor
