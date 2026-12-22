/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Linear VOLE Compression, Regular Block Packing, and Shared-Key Slicing

Algebraic and distributional building blocks for silent VOLE correlation expansion
([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]) over arbitrary finite commutative rings
`R` and characteristic-2 subfield extensions `𝔽₂ ⊆ F`:

1. **Linear matrix compression (`VOLECorrelation.compress`, `VOLECorrelation.Valid.compress`):**
   applying any public matrix `H : Matrix (Fin m) (Fin N) R` coordinatewise to `(u, v, w)` preserves
   the IT-MAC invariant `w = u * Δ + v`.
2. **Regular `t`-block packing (`blockIndexEquiv`, `packBlocks`, `packBlocksEquiv`,
   `regularSparseVec`, `blockSumMatrix`, `blockSumMatrix_mulVec_regularSparseVec`,
   `packBlocks_singlePoint_valid`, `silentVole_compress_valid`):** packs `t` single-point VOLE
   tables indexed by `BitString d` into `Fin (t * 2 ^ d)` and compresses them via `H`.
3. **Subfield `ZMod 2` matrix lifting (`liftBinMatrix`, `subfieldCompress_valid`):** lifts a binary
   matrix `Hbin : Matrix (Fin m) (Fin N) (ZMod 2)` into any characteristic-2 commutative ring `F`
   via `ZMod.castHom`, showing that compressing binary sparse vectors over `ZMod 2` and lifting
   matches matrix compression over `F`.
4. **Shared-`Δ` VOLE slicing (`VOLECorrelation.sliceLeft`, `VOLECorrelation.sliceRight`,
   `voleIdealDist_slice_indep`, `subfieldVole_slice_indep`):** splits a length-`(n₁ + n₂)` VOLE
   correlation into two valid slices sharing the same global key `Δ` with conditionally independent
   coordinates.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.compress`: linear matrix compression of a VOLE
  correlation over an arbitrary commutative ring.
* `Cslib.Crypto.Protocols.VOLE.blockIndexEquiv`, `Cslib.Crypto.Protocols.VOLE.packBlocks`,
  `Cslib.Crypto.Protocols.VOLE.packBlocksEquiv`, `Cslib.Crypto.Protocols.VOLE.regularSparseVec`,
  `Cslib.Crypto.Protocols.VOLE.blockSumMatrix`: `t`-block indexing equivalence, table packing,
  regular sparse single-point vectors, and block-summation parity-check matrix.
* `Cslib.Crypto.Protocols.VOLE.liftBinMatrix`: characteristic-2 ring embedding of a `ZMod 2` matrix
  via `ZMod.castHom`.
* `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.sliceLeft`,
  `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.sliceRight`: left and right shared-`Δ` slices of a
  VOLE correlation of length `n₁ + n₂`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.Valid.compress`: linear matrix compression preserves
  `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.blockSumMatrix_mulVec_regularSparseVec`: left-multiplying a
  regular sparse vector by `blockSumMatrix` recovers its block payload vector.
* `Cslib.Crypto.Protocols.VOLE.packBlocks_singlePoint_valid`,
  `Cslib.Crypto.Protocols.VOLE.silentVole_compress_valid`: packed single-point VOLE correlations and
  their matrix compressions satisfy `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.subfieldCompress_valid`: subfield `ZMod 2` sparse compression lifted
  to a characteristic-2 commutative ring satisfies `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.Valid.sliceLeft`,
  `Cslib.Crypto.Protocols.VOLE.VOLECorrelation.Valid.sliceRight`: slicing preserves
  `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.voleIdealDist_slice_indep`,
  `Cslib.Crypto.Protocols.VOLE.subfieldVole_slice_indep`: conditional independence of shared-`Δ`
  left and right slices for full-ring ideal VOLE and binary-subfield VOLE.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Probability
open scoped BigOperators Matrix

universe u

/-! ### Linear matrix compression -/

namespace VOLECorrelation

/-- Compress a length-`N` VOLE correlation to length `m` by left-multiplying `(u, v, w)` by a public
matrix `H : Matrix (Fin m) (Fin N) R`, keeping the global key `delta` unchanged. -/
@[expose] def compress {R : Type u} [CommRing R] {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) R) (c : VOLECorrelation R N) : VOLECorrelation R m where
  u := H *ᵥ c.u
  v := H *ᵥ c.v
  delta := c.delta
  w := H *ᵥ c.w

/-- Linear matrix compression preserves the VOLE IT-MAC invariant `Valid`. -/
theorem Valid.compress {R : Type u} [CommRing R] {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) R) {c : VOLECorrelation R N} (hc : c.Valid) :
    (c.compress H).Valid := fun i => by
  simpa only [VOLECorrelation.compress, Matrix.mulVec, dotProduct] using
    hc.linearComb (H i)

end VOLECorrelation

/-! ### Regular `t`-block packing and single-point compression -/

section BlockPacking

/-- Canonical equivalence indexing `t` blocks of `BitString d` positions by `Fin (t * 2 ^ d)`. -/
@[expose] def blockIndexEquiv (t d : ℕ) : Fin t × BitString d ≃ Fin (t * 2 ^ d) :=
  (Equiv.prodCongr (Equiv.refl (Fin t)) (BitString.equivFin d)).trans finProdFinEquiv

/-- Flatten `t` block tables `Fin t → BitString d → F` into a single vector of length `t * 2 ^ d`.
-/
@[expose] def packBlocks {F : Type u} {t d : ℕ} (M : Fin t → BitString d → F) :
    Fin (t * 2 ^ d) → F :=
  fun idx =>
    let p := (blockIndexEquiv t d).symm idx
    M p.1 p.2

/-- Explicit equivalence between `t` block tables `Fin t → BitString d → F` and flat vectors
`Fin (t * 2 ^ d) → F`. -/
@[expose] def packBlocksEquiv (F : Type u) (t d : ℕ) :
    (Fin t → BitString d → F) ≃ (Fin (t * 2 ^ d) → F) where
  toFun := packBlocks
  invFun v i x := v (blockIndexEquiv t d (i, x))
  left_inv M := by
    funext i x
    simp only [packBlocks, Equiv.symm_apply_apply]
  right_inv v := by
    funext idx
    simp only [packBlocks, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Regular weight-`t` sparse vector in `Fin (t * 2 ^ d) → F` placing `uBase i` at position `α i`
in block `i` and `0` elsewhere. -/
@[expose] def regularSparseVec {F : Type u} [Zero F] {t d : ℕ}
    (α : Fin t → BitString d) (uBase : Fin t → F) : Fin (t * 2 ^ d) → F :=
  packBlocks fun i x => if x = α i then uBase i else 0

/-- Block-summation parity-check matrix `H : Matrix (Fin t) (Fin (t * 2 ^ d)) F` summing all
`2 ^ d` entries within each block `i : Fin t`. -/
@[expose] def blockSumMatrix (F : Type u) [Zero F] [One F] (t d : ℕ) :
    Matrix (Fin t) (Fin (t * 2 ^ d)) F :=
  fun i c => if ((blockIndexEquiv t d).symm c).1 = i then 1 else 0

/-- Left-multiplying `regularSparseVec α u` by `blockSumMatrix F t d` recovers `u`. -/
theorem blockSumMatrix_mulVec_regularSparseVec {F : Type u} [Semiring F] {t d : ℕ}
    (α : Fin t → BitString d) (u : Fin t → F) :
    blockSumMatrix F t d *ᵥ regularSparseVec α u = u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, blockSumMatrix, regularSparseVec, packBlocks]
  rw [← Equiv.sum_comp (blockIndexEquiv t d), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Packing `t` single-point VOLE tables with punctured positions `α` and payloads `uBase` yields a
valid VOLE correlation of length `t * 2 ^ d`. -/
theorem packBlocks_singlePoint_valid {F : Type u} [Zero F] [Mul F] [Add F] {t d : ℕ}
    {v w : Fin t → BitString d → F} (delta : F) (α : Fin t → BitString d) (uBase : Fin t → F)
    (hw : ∀ i x, w i x = (if x = α i then uBase i else 0) * delta + v i x) :
    (⟨regularSparseVec α uBase, packBlocks v, delta, packBlocks w⟩ :
      VOLECorrelation F (t * 2 ^ d)).Valid := fun idx =>
  hw ((blockIndexEquiv t d).symm idx).1 ((blockIndexEquiv t d).symm idx).2

/-- **Silent-VOLE linear compression validity:** compressing `t` packed single-point VOLE tables by
`H : Matrix (Fin m) (Fin (t * 2 ^ d)) F` produces a valid length-`m` VOLE correlation. -/
theorem silentVole_compress_valid {F : Type u} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) {v w : Fin t → BitString d → F}
    (delta : F) (α : Fin t → BitString d) (uBase : Fin t → F)
    (hw : ∀ i x, w i x = (if x = α i then uBase i else 0) * delta + v i x) :
    (⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks v, delta, H *ᵥ packBlocks w⟩ :
      VOLECorrelation F m).Valid :=
  (packBlocks_singlePoint_valid delta α uBase hw).compress H

end BlockPacking

/-! ### Subfield `ZMod 2` matrix lifting -/

section SubfieldLifting

/-- Lift a binary matrix `Hbin : Matrix (Fin m) (Fin N) (ZMod 2)` into any commutative ring `F` of
characteristic `2` via `ZMod.castHom`. -/
@[expose] def liftBinMatrix (F : Type u) [CommRing F] [CharP F 2] {m N : ℕ}
    (Hbin : Matrix (Fin m) (Fin N) (ZMod 2)) : Matrix (Fin m) (Fin N) F :=
  Hbin.map (ZMod.castHom (dvd_rfl : 2 ∣ 2) F)

/-- **Subfield VOLE compression validity:** compressing `t` binary single-point VOLE tables over
`ZMod 2` and lifting the resulting `u` vector via `ZMod.castHom` matches compression by
`liftBinMatrix F Hbin` and yields a valid VOLE correlation over `F`. -/
theorem subfieldCompress_valid {F : Type u} [CommRing F] [CharP F 2] {m t d : ℕ}
    (Hbin : Matrix (Fin m) (Fin (t * 2 ^ d)) (ZMod 2)) {v w : Fin t → BitString d → F}
    (delta : F) (α : Fin t → BitString d) (uBool : Fin t → Bool)
    (hw : ∀ i x, w i x = (if x = α i then (if uBool i then 1 else 0) else 0) * delta + v i x) :
    let H := liftBinMatrix F Hbin
    let uBin := Hbin *ᵥ regularSparseVec α (fun i => if uBool i then (1 : ZMod 2) else 0)
    (⟨fun j => ZMod.castHom (dvd_rfl : 2 ∣ 2) F (uBin j), H *ᵥ packBlocks v, delta,
      H *ᵥ packBlocks w⟩ : VOLECorrelation F m).Valid := by
  dsimp only
  have hu :
      (fun j => ZMod.castHom (dvd_rfl : 2 ∣ 2) F
        ((Hbin *ᵥ regularSparseVec α (fun i => if uBool i then (1 : ZMod 2) else 0)) j)) =
      liftBinMatrix F Hbin *ᵥ
        regularSparseVec α (fun i => if uBool i then (1 : F) else 0) := by
    ext j
    simp only [liftBinMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      regularSparseVec, packBlocks]
    refine Finset.sum_congr rfl fun idx _ => congrArg _ ?_
    split_ifs <;> simp
  rw [hu]
  exact silentVole_compress_valid (liftBinMatrix F Hbin) delta α _ hw

end SubfieldLifting

/-! ### Shared-`Δ` VOLE slicing -/

namespace VOLECorrelation

/-- Left slice of a length-`(n₁ + n₂)` VOLE correlation onto coordinates `[0, n₁)`, keeping the
shared global key `delta`. -/
@[expose] def sliceLeft {R : Type u} {n₁ n₂ : ℕ} (c : VOLECorrelation R (n₁ + n₂)) :
    VOLECorrelation R n₁ where
  u i := c.u (Fin.castAdd n₂ i)
  v i := c.v (Fin.castAdd n₂ i)
  delta := c.delta
  w i := c.w (Fin.castAdd n₂ i)

/-- Right slice of a length-`(n₁ + n₂)` VOLE correlation onto coordinates `[n₁, n₁ + n₂)`, keeping
the shared global key `delta`. -/
@[expose] def sliceRight {R : Type u} {n₁ n₂ : ℕ} (c : VOLECorrelation R (n₁ + n₂)) :
    VOLECorrelation R n₂ where
  u i := c.u (Fin.natAdd n₁ i)
  v i := c.v (Fin.natAdd n₁ i)
  delta := c.delta
  w i := c.w (Fin.natAdd n₁ i)

/-- The left slice of a valid VOLE correlation is valid. -/
theorem Valid.sliceLeft {R : Type u} [Mul R] [Add R] {n₁ n₂ : ℕ}
    {c : VOLECorrelation R (n₁ + n₂)} (hc : c.Valid) : c.sliceLeft.Valid :=
  fun i => hc (Fin.castAdd n₂ i)

/-- The right slice of a valid VOLE correlation is valid. -/
theorem Valid.sliceRight {R : Type u} [Mul R] [Add R] {n₁ n₂ : ℕ}
    {c : VOLECorrelation R (n₁ + n₂)} (hc : c.Valid) : c.sliceRight.Valid :=
  fun i => hc (Fin.natAdd n₁ i)

end VOLECorrelation

section SlicingIndependence

private theorem uniformOfFintype_splitFin {α β : Type} [Fintype α] [Nonempty α] (n₁ n₂ : ℕ)
    (k : (Fin (n₁ + n₂) → α) → PMF β) :
    (PMF.uniformOfFintype (Fin (n₁ + n₂) → α)).bind k =
      (PMF.uniformOfFintype (Fin n₁ → α)).bind fun f₁ =>
        (PMF.uniformOfFintype (Fin n₂ → α)).bind fun f₂ => k (Fin.append f₁ f₂) := by
  relabel_uniform (Fin.appendEquiv n₁ n₂)

/-- **Shared-`Δ` VOLE slicing independence:** splitting a length-`(n₁ + n₂)` ideal VOLE correlation
into `(c.sliceLeft, c.sliceRight)` distributes identically to drawing one shared uniform key
`delta` and then sampling independent `(u₁, v₁)` and `(u₂, v₂)` for the two slices. -/
theorem voleIdealDist_slice_indep (F : Type) [CommRing F] [Fintype F] [Nonempty F] (n₁ n₂ : ℕ) :
    (voleIdealDist F (n₁ + n₂)).map (fun c => (c.sliceLeft, c.sliceRight)) =
      (PMF.uniformOfFintype F).bind fun delta =>
        (PMF.uniformOfFintype (Fin n₁ → F)).bind fun u₁ =>
          (PMF.uniformOfFintype (Fin n₁ → F)).bind fun v₁ =>
            (PMF.uniformOfFintype (Fin n₂ → F)).bind fun u₂ =>
              (PMF.uniformOfFintype (Fin n₂ → F)).map fun v₂ =>
                (voleSample u₁ v₁ delta, voleSample u₂ v₂ delta) := by
  simp only [voleIdealDist, pmf_norm]
  rw [uniformOfFintype_splitFin (α := F) n₁ n₂]
  have hinner (u₁ : Fin n₁ → F) (u₂ : Fin n₂ → F) :
      ((PMF.uniformOfFintype (Fin (n₁ + n₂) → F)).bind fun v =>
          (PMF.uniformOfFintype F).bind fun delta =>
            PMF.pure
              ((voleSample (Fin.append u₁ u₂) v delta).sliceLeft,
                (voleSample (Fin.append u₁ u₂) v delta).sliceRight)) =
        (PMF.uniformOfFintype (Fin n₁ → F)).bind fun v₁ =>
          (PMF.uniformOfFintype (Fin n₂ → F)).bind fun v₂ =>
            (PMF.uniformOfFintype F).bind fun delta =>
              PMF.pure (voleSample u₁ v₁ delta, voleSample u₂ v₂ delta) := by
    rw [uniformOfFintype_splitFin (α := F) n₁ n₂]
    refine congrArg _ (funext fun v₁ => congrArg _ (funext fun v₂ =>
      congrArg _ (funext fun delta => congrArg PMF.pure ?_)))
    refine Prod.ext ?_ ?_ <;> ext i <;>
      simp [VOLECorrelation.sliceLeft, VOLECorrelation.sliceRight, voleSample]
  simp_rw [hinner]
  pmf_swap

/-- **Shared-`Δ` subfield VOLE slicing independence:** for any fixed global key `delta : F`,
splitting a length-`(n₁ + n₂)` binary-`u` subfield VOLE correlation into
`(c.sliceLeft, c.sliceRight)` distributes identically to sampling independent `(u₁, v₁)` and
`(u₂, v₂)` with the same `delta`. -/
theorem subfieldVole_slice_indep (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (delta : F) (n₁ n₂ : ℕ) :
    ((PMF.uniformOfFintype (Fin (n₁ + n₂) → Bool)).bind fun u =>
        (PMF.uniformOfFintype (Fin (n₁ + n₂) → F)).map fun v =>
          let c : VOLECorrelation F (n₁ + n₂) :=
            voleSample (fun i => if u i then (1 : F) else 0) v delta
          (c.sliceLeft, c.sliceRight)) =
      (PMF.uniformOfFintype (Fin n₁ → Bool)).bind fun u₁ =>
        (PMF.uniformOfFintype (Fin n₁ → F)).bind fun v₁ =>
          (PMF.uniformOfFintype (Fin n₂ → Bool)).bind fun u₂ =>
            (PMF.uniformOfFintype (Fin n₂ → F)).map fun v₂ =>
              (voleSample (fun i => if u₁ i then (1 : F) else 0) v₁ delta,
                voleSample (fun i => if u₂ i then (1 : F) else 0) v₂ delta) := by
  simp only [PMF.map, Function.comp_def]
  rw [uniformOfFintype_splitFin (α := Bool) n₁ n₂]
  have hinner (u₁ : Fin n₁ → Bool) (u₂ : Fin n₂ → Bool) :
      ((PMF.uniformOfFintype (Fin (n₁ + n₂) → F)).bind fun v =>
          PMF.pure
            ((voleSample (fun i => if Fin.append u₁ u₂ i then (1 : F) else 0) v delta).sliceLeft,
              (voleSample (fun i => if Fin.append u₁ u₂ i then (1 : F) else 0) v
                delta).sliceRight)) =
        (PMF.uniformOfFintype (Fin n₁ → F)).bind fun v₁ =>
          (PMF.uniformOfFintype (Fin n₂ → F)).bind fun v₂ =>
            PMF.pure
              (voleSample (fun i => if u₁ i then (1 : F) else 0) v₁ delta,
                voleSample (fun i => if u₂ i then (1 : F) else 0) v₂ delta) := by
    rw [uniformOfFintype_splitFin (α := F) n₁ n₂]
    refine congrArg _ (funext fun v₁ => congrArg _ (funext fun v₂ => congrArg PMF.pure ?_))
    refine Prod.ext ?_ ?_ <;> ext i <;>
      simp [VOLECorrelation.sliceLeft, VOLECorrelation.sliceRight, voleSample]
  simp_rw [hinner]
  pmf_swap

end SlicingIndependence

end Cslib.Crypto.Protocols.VOLE
