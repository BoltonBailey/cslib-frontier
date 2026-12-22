/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.UniformBase
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Uniform Silent-VOLE Base: Ring Dual-LPN, Executable SPVOLE, and Bit Decompositions

Provides the shared uniform strict-PPT base layer consumed by multi-tree SPVOLE hybrids
(`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`), Forward Silent-VOLE, and
Reverse-Gilboa Silent-VOLE:

1. **Regular-noise dual LPN over a `BitRingFamily` (`RegularRingCode`,
   `RegularRingCode.IsEfficient`, `RegularRingCode.parityCheckMatrix`, `RegularRingCode.syndrome`,
   `RegularRingCode.mulVecBlocks`, `RegularRingCode.RingDualLPN`,
   `RegularRingCode.ringDualLPN_bridge_advantage`):** ring-valued uniform-block-weight counterpart
   of `RegularCode.DualLPN` over an arbitrary dyadic `BitRingFamily` `R` (drawing independent
   uniform ring weights in `R.Carrier n`, including `0`; at `R = 𝔽₂` this allows zero blocks
   rather than fixing weight `1` per block, so it does not specialize to `RegularCode.DualLPN`)
   ([BoyleCouteauGilboaIshaiKohlScholl2019], Definition 7, §3.3, p. 16, full version HAL
   `hal-03373123v1`; regular-block context in Remark 9, §3.3, p. 16), with polynomial-time sparse
   syndrome and dense block-compression operations matching `regularSparseVec` and `packBlocks`.
2. **Executable SPVOLE families and Layer-1/2 interfaces (`ExecSPVOLEFamily`,
   `WordSPVOLEExecOut`, `ExecSPVOLEFamily.wordSpvoleExec`, `WordLayer2Out`,
   `ExecSPVOLEFamily.wordLayer2Run`, `Layer1Out`, `WordLayer1Out`, `MultiTreeLayer1`):** lifts
   exact-width `SPVOLEFamily` (`R.bitLen n = n`, forcing dyadic ring cardinality `2 ^ n`) to an
   `ExecBaseOTFamily` with certified strict-PPT single-tree and compressed `t`-tree Layer-2
   execution plus shared Layer-1 interface, alongside shared `BitRingFamily` word helpers
   (`BitRingFamily.getD_encodeVec`, `BitRingFamily.wordLinComb`).
3. **Uniform bit decompositions (`UniformBitDecomp`, `bitVecBitDecomp`):** lifts `RingBitDecomp`
   to polynomial-time word families and instantiates it on `bitVecRingFamilyOf id`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordLinComb`: coordinatewise word-level affine
  combination `base ± vec * Δ` over a `BitRingFamily`.
* `Cslib.Crypto.Protocols.VOLE.RegularRingCode`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.parityCheckMatrixAt`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.parityCheckMatrix`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.mulVecBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndromeSample`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.uniformSample`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPNRealGame`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPNIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.RingDualLPN`: regular ring code and `RingDualLPN`.
* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.toSPVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.WordSPVOLEExecOut`,
  `Cslib.Crypto.Protocols.VOLE.encWordSPVOLEExecOut`,
  `Cslib.Crypto.Protocols.VOLE.encSPVOLEExecInput`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.wordSpvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.WordLayer2Out`, `Cslib.Crypto.Protocols.VOLE.encWordLayer2Out`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.wordLayer2Run`,
  `Cslib.Crypto.Protocols.VOLE.Layer1Out`, `Cslib.Crypto.Protocols.VOLE.WordLayer1Out`,
  `Cslib.Crypto.Protocols.VOLE.encWordLayer1Out`,
  `Cslib.Crypto.Protocols.VOLE.decWordLayer1Out`,
  `Cslib.Crypto.Protocols.VOLE.encMultiTreeSenderInput`,
  `Cslib.Crypto.Protocols.VOLE.encMultiTreeRecvInput`,
  `Cslib.Crypto.Protocols.VOLE.MultiTreeLayer1`,
  `Cslib.Crypto.Protocols.VOLE.MultiTreeLayer1.IsEfficient`: executable SPVOLE family, framed
  encodings, and Layer-1 sampler interface.
* `Cslib.Crypto.Protocols.VOLE.UniformBitDecomp`,
  `Cslib.Crypto.Protocols.VOLE.UniformBitDecomp.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.bitVecBitDecomp`: uniform bit decompositions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.eval_sampleAlphas_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.getD_encodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordLinComb_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordLinComb`: uniform sampling law for `t`
  independent `d`-bit offset words and shared `BitRingFamily` vector indexing and affine
  combination correctness and efficiency.
* `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome_eq_mulVec_regularSparseVec`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.mulVecBlocks_eq_mulVec_packBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome_of_raw_eq`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.poly_syndrome`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.poly_mulVecBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPN_bridge_advantage`: correctness,
  efficiency, and advantage bridge for `RegularRingCode`.
* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.eval_wordSpvoleExec_eq`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_wordSpvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.eval_wordLayer2Run_eq`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_wordLayer2Run`: single-tree and compressed
  `t`-tree Layer-2 execution agreement and uniform strict-PPT certificates.
* `Cslib.Crypto.Protocols.VOLE.bitVecBitDecomp_isEfficient`: efficiency certificate for
  `bitVecBitDecomp`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3 (p. 13) and §3.3 (Definition 7, Remark 8, and Remark 9, p. 16 of HAL
  `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

/-- Sampling `t` independent fair-coin words of length `d` matches uniform sampling in
`Fin t → BitString d` pushed forward along coordinatewise `List.ofFn`. -/
theorem eval_sampleAlphas_eq (t d : ℕ) :
    ProbComp.eval ((List.range t).mapM fun _ => BitString.sampleList d) =
      (ProbComp.eval (ProbComp.uniform (Fin t → BitString d))).map
        fun α => List.ofFn fun i => List.ofFn (α i) := by
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin t => ProbComp.uniform (BitString d)) List.ofFn
    (fun _ => by rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform])]
  simp only [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]

/-- Decoding coordinatewise `List.ofFn`-encoded bit-strings via `BitString.ofList` and `List.getD`
recovers the original vector `α`. -/
theorem ofList_getD_alphas {t d : ℕ} (α : Fin t → BitString d) :
    (fun i : Fin t => BitString.ofList d ((List.ofFn fun r => List.ofFn (α r)).getD i.val [])) =
      α :=
  funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn]

/-- Mapping a strict-PPT step over `List.range (len a)` is uniform strict-PPT. -/
theorem isPPTOn_rangeMapM {α β : Type} {eα : α ↪ List Bool} {eβ : β ↪ List Bool}
    {len : α → ℕ} {body : α → ℕ → ProbComp β}
    (hlen : ComputableInPolyTime len eα encUnary)
    (hbody : IsPPTOn (encProd eα encUnary) eβ fun p => body p.1 p.2) :
    IsPPTOn eα (encList eβ) fun a => (List.range (len a)).mapM (body a) :=
  hbody.mapMWith (ComputableInPolyTime.range.comp hlen)

/-- Indexing into `R.encodeVec n v` at `i : Fin k` via `List.getD` recovers `R.encodeElem n (v i)`.
-/
theorem BitRingFamily.getD_encodeVec (R : BitRingFamily) {n k : ℕ} (v : Fin k → R.Carrier n)
    (i : Fin k) (d : List Bool) :
    (R.encodeVec n v).getD i.val d = R.encodeElem n (v i) := by
  simp [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, i.isLt]

/-- Coordinatewise word-level affine combination `base ± vec * Δ` over `R` (`isAdd = true` computes
`base + vec * Δ`; `isAdd = false` computes `base - vec * Δ`). -/
def BitRingFamily.wordLinComb (R : BitRingFamily) (isAdd : Bool) (n k : ℕ)
    (base vec : List (List Bool)) (Δ : List Bool) : List (List Bool) :=
  (List.range k).map fun i =>
    let b := base.getD i []
    let uv := R.wordMul n (vec.getD i []) Δ
    if isAdd then R.wordAdd n b uv else R.wordSub n b uv

/-- `R.wordLinComb` agrees with coordinatewise `base i + vec i * Δ` (`isAdd = true`) or
`base i - vec i * Δ` (`isAdd = false`) on encoded ring vectors. -/
theorem BitRingFamily.wordLinComb_eq (R : BitRingFamily) (isAdd : Bool) (n k : ℕ)
    (base vec : Fin k → R.Carrier n) (Δ : R.Carrier n) :
    R.wordLinComb isAdd n k (R.encodeVec n base) (R.encodeVec n vec) (R.encodeElem n Δ) =
      R.encodeVec n fun i => if isAdd then base i + vec i * Δ else base i - vec i * Δ :=
  List.ext_getElem (by simp [BitRingFamily.wordLinComb, BitRingFamily.encodeVec]) fun i hi _ => by
    have hi' : i < k := by simpa [BitRingFamily.wordLinComb] using hi
    simp only [BitRingFamily.wordLinComb, BitRingFamily.encodeVec, BitRingFamily.encodeElem,
      List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some, R.wordMul_eq]
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact R.wordSub_eq n _ _
    · simp only [↓reduceIte]
      exact R.wordAdd_eq n _ _

/-- `R.wordLinComb` is polynomial-time computable when `R` is efficient. -/
theorem BitRingFamily.poly_wordLinComb {R : BitRingFamily} (hR : R.IsEfficient) (isAdd : Bool)
    {α : Type} {encIn : α ↪ List Bool} {param k : α → ℕ}
    {base vec : α → List (List Bool)} {Δ : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hbase : ComputableInPolyTime base encIn (encList encBits))
    (hvec : ComputableInPolyTime vec encIn (encList encBits))
    (hΔ : ComputableInPolyTime Δ encIn encBits) :
    ComputableInPolyTime
      (fun a => R.wordLinComb isAdd (param a) (k a) (base a) (vec a) (Δ a))
      encIn (encList encBits) := by
  have ⟨_, _, _, _, _⟩ := hR
  realize_ppt [BitRingFamily.wordLinComb, BitRingFamily.wordSub]

/-! ## 1. `RegularRingCode` and Standard `RingDualLPN` Assumption -/

section RegularRingCodeSection

/-- A public linear code over a dyadic finite commutative ring family `R` for regular noise, given
by its columns: `column n j x` encodes the column of block `j` at offset `x` as a list of
`length n` ring-element words. -/
structure RegularRingCode (R : BitRingFamily) where
  /-- Number `t` of regular blocks. -/
  blocks : ℕ → ℕ
  /-- Depth `d` of each block (`2 ^ d` positions indexed by `BitString d`). -/
  blockDepth : ℕ → ℕ
  /-- Output syndrome length `m`. -/
  length : ℕ → ℕ
  /-- Column `(j, x)` encoded as a list of `length n` words in `R.Carrier n`. -/
  column : ℕ → ℕ → List Bool → List (List Bool)

namespace RegularRingCode

variable {R : BitRingFamily}

/-- Uniform deterministic polynomial-time efficiency bundle for a `RegularRingCode`. -/
structure IsEfficient (C : RegularRingCode R) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : R.IsEfficient
  /-- `blocks` is unary-polytime computable. -/
  blocks : ComputableInPolyTime C.blocks encUnary encUnary
  /-- `blockDepth` is unary-polytime computable. -/
  blockDepth : ComputableInPolyTime C.blockDepth encUnary encUnary
  /-- `length` is unary-polytime computable. -/
  length : ComputableInPolyTime C.length encUnary encUnary
  /-- `column` is polytime computable. -/
  column : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => C.column p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encBits)) (encList encBits)
  /-- Block length `2 ^ C.blockDepth n` is polynomially bounded in `n`. -/
  twoPowD : PolynomiallyBounded fun n => 2 ^ C.blockDepth n

/-- Replace the block-depth schedule of `C` with an explicit schedule `d`. -/
abbrev withBlockDepth (C : RegularRingCode R) (d : ℕ → ℕ) : RegularRingCode R :=
  { C with blockDepth := d }

/-- Replacing the block-depth schedule of an efficient `RegularRingCode` by a unary-polytime
schedule `d` with polynomially bounded `2 ^ d n` preserves `RegularRingCode.IsEfficient`. -/
theorem IsEfficient.withBlockDepth {C : RegularRingCode R} (hC : C.IsEfficient) {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (htwo : PolynomiallyBounded fun n => 2 ^ d n) : (C.withBlockDepth d).IsEfficient :=
  ⟨hC.ring, hC.blocks, hd, hC.length, hC.column, htwo⟩

/-- Parity-check matrix of `C` at parameter `n` with explicit block depth `d` (equals
`C.parityCheckMatrix n` when `d = C.blockDepth n`). -/
@[expose] def parityCheckMatrixAt (C : RegularRingCode R) (n d : ℕ) :
    Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ d)) (R.Carrier n) :=
  fun i idx =>
    let p := (blockIndexEquiv (C.blocks n) d).symm idx
    R.decodeElem n ((C.column n p.1.val (List.ofFn p.2)).getD i.val [])

/-- The parity-check matrix `H : Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ C.blockDepth n))
(R.Carrier n)` of `C` at security parameter `n`. -/
abbrev parityCheckMatrix (C : RegularRingCode R) (n : ℕ) :
    Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ C.blockDepth n)) (R.Carrier n) :=
  C.parityCheckMatrixAt n (C.blockDepth n)

/-- Word-level sparse syndrome `H *ᵥ regularSparseVec α uBase`, summing `C.column n j (offsets[j])
* weights[j]` across all `C.blocks n` blocks. -/
def syndrome (C : RegularRingCode R) (n : ℕ) (offsets weights : List (List Bool)) :
    List (List Bool) :=
  let cols := (List.range (C.blocks n)).map fun j =>
    C.column n j (BitString.listRow (C.blockDepth n) 0 (offsets.getD j []))
  (List.range (C.length n)).map fun i =>
    R.wordSum n ((List.range (C.blocks n)).map fun j =>
      R.wordMul n
        (BitString.listRow (R.bitLen n) 0 ((cols.getD j []).getD i []))
        (BitString.listRow (R.bitLen n) 0 (weights.getD j [])))

/-- Word-level block compression `H *ᵥ packBlocks M` over `C.blocks n` blocks of `2 ^ C.blockDepth
n` ring-element words in `BitString.enumList` order. -/
def mulVecBlocks (C : RegularRingCode R) (n : ℕ) (blocks : List (List (List Bool))) :
    List (List Bool) :=
  let xs := BitString.enumList (C.blockDepth n)
  let cols := (List.range (C.blocks n)).map fun j => xs.map fun x => C.column n j x
  (List.range (C.length n)).map fun i =>
    R.wordSum n ((List.range (C.blocks n)).map fun j =>
      let blk := blocks.getD j []
      let cblk := cols.getD j []
      R.wordSum n ((List.range xs.length).map fun r =>
        R.wordMul n
          (BitString.listRow (R.bitLen n) 0 ((cblk.getD r []).getD i []))
          (BitString.listRow (R.bitLen n) 0 (blk.getD r []))))

/-- `C.syndrome` agrees with `C.parityCheckMatrix n *ᵥ regularSparseVec α uBase`. -/
theorem syndrome_eq_mulVec_regularSparseVec (C : RegularRingCode R) (n : ℕ)
    (α : Fin (C.blocks n) → BitString (C.blockDepth n))
    (uBase : Fin (C.blocks n) → R.Carrier n) :
    C.syndrome n (List.ofFn fun j => List.ofFn (α j)) (R.encodeVec n uBase) =
      R.encodeVec n (C.parityCheckMatrix n *ᵥ regularSparseVec α uBase) :=
  List.ext_getElem (by simp [syndrome, BitRingFamily.encodeVec]) fun i hi _ => by
    simp only [syndrome, List.length_map, List.length_range] at hi
    simp only [syndrome, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, Matrix.mulVec, dotProduct, parityCheckMatrix, parityCheckMatrixAt,
      regularSparseVec, packBlocks]
    rw [R.wordSum_map_range_eq n (C.blocks n) _ _ fun j => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
            List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
            BitString.listRow_zero, BitString.ofList_ofFn, ← R.encodeElem_decodeElem_eq_listRow,
            R.decodeElem_encodeElem]
          exact R.wordMul_eq n _ _,
      ← Equiv.sum_comp (blockIndexEquiv (C.blocks n) (C.blockDepth n)), Fintype.sum_prod_type]
    exact congrArg (R.encodeElem n) (Finset.sum_congr rfl fun j _ => by
      simp [Equiv.symm_apply_apply, mul_ite, mul_zero, Finset.sum_ite_eq'])

/-- `syndrome_eq_mulVec_regularSparseVec` at an explicit depth `d` equal to `C.blockDepth n`. -/
theorem syndrome_eq_mulVec_regularSparseVec_of_eq (C : RegularRingCode R) (n d : ℕ)
    (hd : C.blockDepth n = d) (α : Fin (C.blocks n) → BitString d)
    (uBase : Fin (C.blocks n) → R.Carrier n) :
    C.syndrome n (List.ofFn fun j => List.ofFn (α j)) (R.encodeVec n uBase) =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ regularSparseVec α uBase) := by
  subst hd; exact C.syndrome_eq_mulVec_regularSparseVec n α uBase

/-- `C.mulVecBlocks` agrees with `C.parityCheckMatrix n *ᵥ packBlocks M` on `enumList`-ordered
block encodings. -/
theorem mulVecBlocks_eq_mulVec_packBlocks (C : RegularRingCode R) (n : ℕ)
    (M : Fin (C.blocks n) → BitString (C.blockDepth n) → R.Carrier n) :
    C.mulVecBlocks n (List.ofFn fun j => R.encodeVec n fun r : Fin (2 ^ C.blockDepth n) =>
        M j ((BitString.equivFin (C.blockDepth n)).symm r)) =
      R.encodeVec n (C.parityCheckMatrix n *ᵥ packBlocks M) :=
  List.ext_getElem (by simp [mulVecBlocks, BitRingFamily.encodeVec]) fun i hi _ => by
    simp only [mulVecBlocks, List.length_map, List.length_range] at hi
    simp only [mulVecBlocks, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, BitString.length_enumList, Matrix.mulVec, dotProduct, parityCheckMatrix,
      parityCheckMatrixAt, packBlocks]
    rw [R.wordSum_map_range_eq n (C.blocks n) _ _ fun j =>
          R.wordSum_map_range_eq n (2 ^ C.blockDepth n) _ _ fun r => by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
              List.getElem?_ofFn, j.isLt, r.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
              BitString.enumList_eq_ofFn, ← R.encodeElem_decodeElem_eq_listRow,
              R.decodeElem_encodeElem]
            exact R.wordMul_eq n _ _,
      ← Equiv.sum_comp (blockIndexEquiv (C.blocks n) (C.blockDepth n)), Fintype.sum_prod_type]
    exact congrArg (R.encodeElem n) (Finset.sum_congr rfl fun j _ => by
      rw [← Equiv.sum_comp (BitString.equivFin (C.blockDepth n)).symm]
      simp)

/-- `mulVecBlocks_eq_mulVec_packBlocks` at an explicit depth `d` equal to `C.blockDepth n`. -/
theorem mulVecBlocks_eq_mulVec_packBlocks_of_eq (C : RegularRingCode R) (n d : ℕ)
    (hd : C.blockDepth n = d) (M : Fin (C.blocks n) → BitString d → R.Carrier n) :
    C.mulVecBlocks n (List.ofFn fun j => R.encodeVec n fun r : Fin (2 ^ d) =>
        M j ((BitString.equivFin d).symm r)) =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ packBlocks M) := by
  subst hd; exact C.mulVecBlocks_eq_mulVec_packBlocks n M

/-- `C.syndrome` on arbitrary raw word lists agrees with `C.parityCheckMatrixAt n d *ᵥ
regularSparseVec` on the decoded offsets and weights. -/
theorem syndrome_of_raw_eq (C : RegularRingCode R) (n d : ℕ) (hd : C.blockDepth n = d)
    (αs weights : List (List Bool)) :
    C.syndrome n αs weights =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ
        regularSparseVec (fun i : Fin (C.blocks n) => BitString.ofList d (αs.getD i.val []))
          (R.decodeVec n (C.blocks n) weights)) := by
  rw [← C.syndrome_eq_mulVec_regularSparseVec_of_eq n d hd]
  simp only [syndrome]
  refine List.map_congr_left fun i _ => congrArg (R.wordSum n) (List.map_congr_left fun j hj => ?_)
  have hjl : j < C.blocks n := List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hjl,
    Option.map_some, Option.getD_some, BitRingFamily.encodeVec, List.getElem?_ofFn, ↓reduceDIte,
    R.encodeElem_decodeElem_eq_listRow, BitRingFamily.decodeVec, hd, BitString.listRow_zero,
    BitString.ofList_ofFn]

/-- `C.syndrome` is polynomial-time computable when `C` is efficient. -/
theorem poly_syndrome {C : RegularRingCode R} (hC : C.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {offsets weights : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hoff : ComputableInPolyTime offsets encIn (encList encBits))
    (hw : ComputableInPolyTime weights encIn (encList encBits)) :
    ComputableInPolyTime (fun a => C.syndrome (param a) (offsets a) (weights a))
      encIn (encList encBits) := by
  have ⟨⟨_, _, _, _, _⟩, _, _, _, _, _⟩ := hC
  have := BitRingFamily.poly_wordSum hC.ring (encIn := encProd encUnary (encList encBits))
    (param := Prod.fst) (xs := Prod.snd) (by realize_ppt) (by realize_ppt)
  realize_ppt [syndrome]

/-- `C.mulVecBlocks` is polynomial-time computable when `C` is efficient. -/
theorem poly_mulVecBlocks {C : RegularRingCode R} (hC : C.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {blocks : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hblks : ComputableInPolyTime blocks encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => C.mulVecBlocks (param a) (blocks a))
      encIn (encList encBits) := by
  have ⟨⟨_, _, _, _, _⟩, _, _, _, _, _⟩ := hC
  have := BitRingFamily.poly_wordSum hC.ring (encIn := encProd encUnary (encList encBits))
    (param := Prod.fst) (xs := Prod.snd) (by realize_ppt) (by realize_ppt)
  have := poly_bitsEnumList_le hC.twoPowD hparam (hC.blockDepth.comp hparam) (fun _ => le_rfl)
  realize_ppt [mulVecBlocks]

/-- Sample a regular-noise ring dual-LPN syndrome in word form. -/
@[expose] noncomputable def syndromeSample (C : RegularRingCode R) (n : ℕ) :
    ProbComp (List (List Bool)) := do
  let offsets ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (C.blockDepth n)
  let weights ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (R.bitLen n)
  return C.syndrome n offsets weights

/-- Sample a uniform length-`C.length n` ring vector in word form. -/
@[expose] noncomputable def uniformSample (C : RegularRingCode R) (n : ℕ) :
    ProbComp (List (List Bool)) :=
  (List.range (C.length n)).mapM fun _ => BitString.sampleList (R.bitLen n)

/-- Real distinguishing game for regular-noise dual LPN over a `BitRingFamily`. -/
@[expose] noncomputable def ringDualLPNRealGame (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (C.syndromeSample n >>= D n)

/-- Ideal distinguishing game for regular-noise dual LPN over a `BitRingFamily`. -/
@[expose] noncomputable def ringDualLPNIdealGame (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (C.uniformSample n >>= D n)

/-- **Dual LPN with regular noise over a finite ring** ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 7 (`(D, C, R)-dual-LPN`), §3.3, p. 16, in the full version `hal-03373123v1`;
regular-block context in Remark 9, §3.3, p. 16): the syndrome `H *ᵥ e` of a regular
`C.blocks n`-block noise vector with block length `2 ^ C.blockDepth n` and independent uniform
ring weights in `R.Carrier n` is computationally indistinguishable from a uniform length-`C.length
n` ring vector against uniform strict-PPT distinguishers reading `encWordVecInput`.

Deviations from [BoyleCouteauGilboaIshaiKohlScholl2019] Definition 7 and Remark 9:
* The code is a fixed public family given by `C.column` in place of a sampled parity-check matrix
  `H ← C⊥` passed to the distinguisher, and `C.IsEfficient` is not bundled into `RingDualLPN`:
  `C.length n = 0` or `R.bitLen n = 0` makes the assumption trivially true, superpolynomial
  `C.length n` or `R.bitLen n` widens the distinguisher's input-length clock, and an uncomputable
  `C.column` is not passed to uniform `D`.
* No surjectivity guard is imposed: over a general finite commutative ring (possibly with zero
  divisors), non-surjectivity of `H.mulVec` replaces Remark 8's field-rank condition, and
  falsifying the assumption against uniform strict-PPT `D` requires an efficiently computable
  distinguishing relation (such as `H = 0`), not an arbitrary uncomputable `C`.
* Regular noise over the dyadic `BitRingFamily` `R` has power-of-two block length
  `2 ^ C.blockDepth n` and independent uniform weights in `R.Carrier n` including `0` (matching
  `ProbComp.uniform (Fin t → R.Carrier n)`), giving `Pr[e = 0] = |R.Carrier n| ^ (-(C.blocks n))`
  and expected Hamming weight `t * (1 - 1 / |R.Carrier n|)` (contrasting with Remark 9's strictly
  nonzero weight-1-per-block regular noise over `𝔽₂`, so at `R = 𝔽₂` it allows zero blocks and
  does not specialize to `RegularCode.DualLPN`).
* Distinguishers are uniform strict-PPT machines without advice reading `encWordVecInput` in place
  of `poly(λ)`-size circuits (§3, p. 13). -/
@[expose] def RingDualLPN (C : RegularRingCode R) : Prop :=
  Game.Indistinguishable C.ringDualLPNRealGame C.ringDualLPNIdealGame
    (fun D => IsPPTOn encWordVecInput encBool fun p => D p.1 p.2)

/-- Exact bridge equating concrete `ringDualLPNReal`/`ringDualLPNIdeal` advantage on
`C.parityCheckMatrix n` with
`Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n)`. -/
theorem ringDualLPN_bridge_advantage (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ringDualLPNReal (C.parityCheckMatrix n)
          (ProbComp.uniform (Fin (C.blocks n) → R.Carrier n))
          (fun u => D n (R.encodeVec n u)))
        (ringDualLPNIdeal (C.length n) (fun u => D n (R.encodeVec n u))) =
      Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n) := by
  congr 1
  · simp only [ringDualLPNReal, ringDualLPNRealGame, syndromeSample, pmf_norm,
      eval_sampleAlphas_eq, R.eval_sampleVec_eq_uniform, C.syndrome_eq_mulVec_regularSparseVec]
  · simp only [ringDualLPNIdeal, ringDualLPNIdealGame, uniformSample, pmf_norm,
      R.eval_sampleVec_eq_uniform]

/-- Depth-equality bridge for concrete `ringDualLPNReal`/`ringDualLPNIdeal` advantage on
`C.parityCheckMatrixAt n d`. -/
theorem ringDualLPN_bridge_advantage_of_eq (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n d : ℕ) (hd : C.blockDepth n = d) :
    Game.advantage
        (ringDualLPNReal (C.parityCheckMatrixAt n d)
          (ProbComp.uniform (Fin (C.blocks n) → R.Carrier n))
          (fun u => D n (R.encodeVec n u)))
        (ringDualLPNIdeal (C.length n) (fun u => D n (R.encodeVec n u))) =
      Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n) := by
  subst hd; exact C.ringDualLPN_bridge_advantage D n

end RegularRingCode

end RegularRingCodeSection

/-! ## 2. Executable SPVOLE Family, Single-Tree Execution, and Layer-1 Interface -/

section ExecSPVOLE

/-- Uniform asymptotic interactive SPVOLE family over an exact-width dyadic finite commutative
ring family (`R.bitLen n = n`, forcing cardinality `2 ^ n`) equipped with an executable Base-OT
family (`ExecBaseOTFamily`) so multi-layer reductions can execute real SPVOLE trees in strict PPT.
-/
structure ExecSPVOLEFamily where
  /-- Growing dyadic commutative ring family. -/
  R : BitRingFamily
  /-- Exact bit-width alignment `R.bitLen n = n` with `n`-bit GGM leaves. -/
  hbitLen : ∀ n, R.bitLen n = n
  /-- Word-level length-doubling generator. -/
  generator : List Bool → List Bool
  /-- Output length schedule of `generator`. -/
  genLen : ℕ → ℕ
  /-- `generator` outputs exact length `genLen s.length`. -/
  hgenLen : ∀ s, (generator s).length = genLen s.length
  /-- `generator` produces at least `2 * n` output bits on `n`-bit seeds. -/
  hdouble : ∀ n, 2 * n ≤ genLen n
  /-- Growing-batch executable Base-OT family over `BitString n`. -/
  otFam : ExecBaseOTFamily (fun n => BitString n) id (fun _ => Equiv.refl _)

/-- GGM tree depth schedule `F.otFam.d`. -/
abbrev ExecSPVOLEFamily.d (F : ExecSPVOLEFamily) : ℕ → ℕ := F.otFam.d

/-- Project an `ExecSPVOLEFamily` to its underlying `SPVOLEFamily`. -/
abbrev ExecSPVOLEFamily.toSPVOLEFamily (F : ExecSPVOLEFamily) : SPVOLEFamily where
  R := F.R
  hbitLen := F.hbitLen
  generator := F.generator
  genLen := F.genLen
  hgenLen := F.hgenLen
  hdouble := F.hdouble
  otFam := F.otFam.toBaseOTFamily

/-- Uniform strict-PPT efficiency bundle for an `ExecSPVOLEFamily`. -/
structure ExecSPVOLEFamily.IsEfficient (F : ExecSPVOLEFamily) : Prop where
  /-- Underlying `SPVOLEFamily` is efficient. -/
  toSPVOLE : F.toSPVOLEFamily.IsEfficient
  /-- Underlying `ExecBaseOTFamily.wordExec` is uniform strict-PPT. -/
  wordExec : IsPPTOn encWordBaseOTExecInput encWordBaseOTExecResult fun p =>
    F.otFam.wordExec p.1 p.2.1 p.2.2

/-- Word-encoded execution output of a single interactive SPVOLE tree. -/
@[ext] structure WordSPVOLEExecOut where
  /-- Receiver's output tag vector `w`. -/
  w : List (List Bool)
  /-- Corrupted VOLE-Receiver view. -/
  receiverView : WordSPVOLEReceiverView
  /-- Sender's output mask vector `v`. -/
  v : List (List Bool)
  /-- Corrupted VOLE-Sender view. -/
  senderView : WordSPVOLESenderView
  deriving DecidableEq

/-- Framed encoding of `WordSPVOLEExecOut` in field order `w, receiverView, v, senderView`: `w`
(`encList encBits`), `receiverView` (`encWordSPVOLEReceiverView`), and `v` (`encList encBits`) are
length-framed via nested `encProd`, and `senderView` (`encWordSPVOLESenderView`) is trailing. -/
enc_structure encWordSPVOLEExecOut : WordSPVOLEExecOut where
  w : (encList encBits), receiverView : encWordSPVOLEReceiverView,
  v : (encList encBits), senderView : encWordSPVOLESenderView

/-- Word-encoded output `(corr, spS, spR)` of running `C.blocks n` parallel interactive SPVOLE
trees and compressing via `C.withBlockDepth F.d`. -/
@[ext] structure WordLayer2Out where
  /-- Compressed length-`C.length n` VOLE correlation. -/
  corr : WordVOLECorr
  /-- Layer-2 SPVOLE corrupted-sender views across all `C.blocks n` trees. -/
  spS : List WordSPVOLESenderView
  /-- Layer-2 SPVOLE corrupted-receiver views across all `C.blocks n` trees. -/
  spR : List WordSPVOLEReceiverView
  deriving DecidableEq

/-- Framed encoding of `WordLayer2Out` in field order `corr, spS, spR`: `corr` (`encWordVOLECorr`)
and `spS` (`encList encWordSPVOLESenderView`) are length-framed via nested `encProd`, and `spR`
(`encList encWordSPVOLEReceiverView`) is trailing. -/
enc_structure encWordLayer2Out : WordLayer2Out where
  corr : encWordVOLECorr, spS : (encList encWordSPVOLESenderView),
  spR : (encList encWordSPVOLEReceiverView)

/-- Framed encoding of `(1ⁿ, wBase, α, uBase, vBase)` for `wordSpvoleExec`: `n` (`encUnary`),
`wBase` (`encBits`), `α` (`encBits`), and `uBase` (`encBits`) are length-framed via nested
`encProd`, and `vBase` (`encBits`) is trailing. -/
abbrev encSPVOLEExecInput : ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- Typed Layer-1 output passed into the `t`-tree SPVOLE compression layer. -/
@[ext] structure Layer1Out (F Aux : Type) (t : ℕ) where
  /-- Auxiliary Layer-1 state or view preserved across Layer-2 hybrids. -/
  aux : Aux
  /-- Global VOLE key `Δ`. -/
  delta : F
  /-- Base-VOLE sender vector `uBase`. -/
  uBase : Fin t → F
  /-- Base-VOLE sender mask vector `vBase`. -/
  vBase : Fin t → F
  /-- Base-VOLE receiver tag vector `wBase`. -/
  wBase : Fin t → F

/-- Word-encoded Layer-1 output passed into word-level multi-tree SPVOLE hybrids. -/
@[ext] structure WordLayer1Out where
  /-- Encoded auxiliary Layer-1 state or view. -/
  aux : List Bool
  /-- Encoded global VOLE key `Δ`. -/
  delta : List Bool
  /-- Encoded base-VOLE sender vector `uBase`. -/
  uBase : List (List Bool)
  /-- Encoded base-VOLE sender mask vector `vBase`. -/
  vBase : List (List Bool)
  /-- Encoded base-VOLE receiver tag vector `wBase`. -/
  wBase : List (List Bool)
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `WordLayer1Out` in field order `aux,
delta, uBase, vBase, wBase`: `aux` (`Decoder.bits`), `delta` (`Decoder.bits`), `uBase`
(`Decoder.list Decoder.bits`), and `vBase` (`Decoder.list Decoder.bits`) are length-framed via
nested `encProd`, and `wBase` (`Decoder.list Decoder.bits`) is trailing. -/
dec_structure encWordLayer1Out decWordLayer1Out : WordLayer1Out where
  aux : Decoder.bits, delta : Decoder.bits, uBase : (Decoder.list Decoder.bits),
  vBase : (Decoder.list Decoder.bits), wBase : (Decoder.list Decoder.bits)

/-- Encode a typed `Layer1Out` into `WordLayer1Out` using `encAux`. -/
@[expose] def encodeLayer1Out (R : BitRingFamily) (n : ℕ) {Aux : Type} {t : ℕ}
    (encAux : Aux → List Bool) (l1 : Layer1Out (R.Carrier n) Aux t) : WordLayer1Out :=
  ⟨encAux l1.aux, R.encodeElem n l1.delta, R.encodeVec n l1.uBase, R.encodeVec n l1.vBase,
    R.encodeVec n l1.wBase⟩

/-- Framed encoding of `(1ⁿ, aux, corr, spvoleViews)` for multi-tree corrupted-sender
distinguishers: `n` (`encUnary`), `aux` (`encBits`), and `corr` (`encWordVOLECorr`) are
length-framed via nested `encProd`, and `spvoleViews` (`encList encWordSPVOLESenderView`) is
trailing. -/
abbrev encMultiTreeSenderInput :
    ℕ × List Bool × WordVOLECorr × List WordSPVOLESenderView ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList encWordSPVOLESenderView)))

/-- Framed encoding of `(1ⁿ, aux, corr, spvoleViews)` for multi-tree corrupted-receiver
distinguishers: `n` (`encUnary`), `aux` (`encBits`), and `corr` (`encWordVOLECorr`) are
length-framed via nested `encProd`, and `spvoleViews` (`encList encWordSPVOLEReceiverView`) is
trailing. -/
abbrev encMultiTreeRecvInput :
    ℕ × List Bool × WordVOLECorr × List WordSPVOLEReceiverView ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList encWordSPVOLEReceiverView)))

namespace ExecSPVOLEFamily

/-- Encode a typed `SPVOLEExecOut` into `WordSPVOLEExecOut`. -/
@[expose] def encodeExecOut (F : ExecSPVOLEFamily) (n : ℕ)
    (out : SPVOLEExecOut n (F.d n) (F.R.Carrier n) (List Bool) (List Bool)) : WordSPVOLEExecOut :=
  ⟨F.toSPVOLEFamily.encodeFieldVec n out.w, F.toSPVOLEFamily.encodeReceiverView n out.receiverView,
    F.toSPVOLEFamily.encodeFieldVec n out.v, F.toSPVOLEFamily.encodeSenderView n out.senderView⟩

/-- Word-level interactive SPVOLE execution matching `spvoleExec`. -/
noncomputable def wordSpvoleExec (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp WordSPVOLEExecOut := do
  let S := F.toSPVOLEFamily
  let s ← BitString.sampleList n
  let αC := BitString.listRow (F.d n) 0 α
  let otRes ← F.otFam.wordExec n (S.wordLevelSums n s) (αC.map Bool.not)
  let w := S.wordTreeLeaves n s
  let wBaseC := BitString.listRow (F.R.bitLen n) 0 wBase
  let uBaseC := BitString.listRow (F.R.bitLen n) 0 uBase
  let vBaseC := BitString.listRow (F.R.bitLen n) 0 vBase
  let msgSum := S.wordTreeMsgSum n wBaseC s
  let chC := S.otFam.wordCanonMsgs n otRes.chosen
  let v := S.wordSenderOut n vBaseC αC chC msgSum
  return ⟨w, ⟨s, wBaseC, otRes.trS⟩, v, ⟨αC, uBaseC, vBaseC, chC, otRes.trR, msgSum, v⟩⟩

/-- Distributional agreement of `F.wordSpvoleExec` with `spvoleExec`. -/
theorem eval_wordSpvoleExec_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) :
    ProbComp.eval (F.wordSpvoleExec n wBase α uBase vBase) =
      (ProbComp.eval (spvoleExec (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
        (F.otFam.ot n) (F.R.decodeElem n wBase) (BitString.ofList (F.d n) α)
        (F.R.decodeElem n uBase) (F.R.decodeElem n vBase))).map (F.encodeExecOut n) := by
  simp only [wordSpvoleExec, spvoleExec, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_uniform, ← F.R.encodeElem_decodeElem_eq_listRow, BitString.listRow_zero,
    List.map_ofFn, Function.comp_def, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [F.toSPVOLEFamily.wordLevelSums_eq n s, BaseOTFamily.encodePairs]
  have hOT := F.otFam.eval_wordExec_eq n (spvoleLevelSums (F.toSPVOLEFamily.fixedGen n) (F.d n) s)
    (fun l => !(BitString.ofList (F.d n) α l))
  have hdec (ch) : F.otFam.toBaseOTFamily.decodeMsgs n (List.ofFn fun i => List.ofFn (ch i)) = ch :=
    by simpa only [Equiv.refl_apply] using F.otFam.toBaseOTFamily.decodeMsgs_ofFn n ch
  simp only [Equiv.refl_apply] at hOT ⊢
  rw [hOT]
  simp only [pmf_norm, encodeExecOut, SPVOLEFamily.encodeReceiverView,
    SPVOLEFamily.encodeSenderView, F.toSPVOLEFamily.wordTreeLeaves_eq n s,
    F.toSPVOLEFamily.wordTreeMsgSum_eq n, F.otFam.toBaseOTFamily.wordCanonMsgs_eq, hdec,
    Equiv.refl_apply, F.toSPVOLEFamily.wordSenderOut_eq]

attribute [local fun_prop] SPVOLEFamily.poly_wordLevelSums SPVOLEFamily.poly_wordTreeLeaves
  BaseOTFamily.poly_wordCanonMsgs SPVOLEFamily.poly_wordTreeMsgSum SPVOLEFamily.poly_wordSenderOut
  isPPTOn_rangeMapM RegularRingCode.poly_syndrome RegularRingCode.poly_mulVecBlocks

/-- Uniform strict-PPT certificate for `F.wordSpvoleExec`. -/
theorem isPPTOn_wordSpvoleExec {F : ExecSPVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encSPVOLEExecInput encWordSPVOLEExecOut fun p =>
      F.wordSpvoleExec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := hF.toSPVOLE
  have := hF.toSPVOLE.ot
  have := hF.toSPVOLE.ot.d
  have := hF.toSPVOLE.ring.bitLen
  have := hF.wordExec
  realize_ppt [wordSpvoleExec]

/-- Word-level `C.blocks n`-tree Layer-2 interactive SPVOLE execution and `C.withBlockDepth F.d`
compression from a word-encoded Layer-1 base correlation `gCorr` and puncture offsets `αs`. -/
noncomputable def wordLayer2Run (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (αs : List (List Bool)) (gCorr : WordVOLECorr) : ProbComp WordLayer2Out := do
  let pOuts ← (List.range (C.blocks n)).mapM fun i => F.wordSpvoleExec n
    (gCorr.w.getD i []) (αs.getD i []) (gCorr.u.getD i []) (gCorr.v.getD i [])
  let C' := C.withBlockDepth F.d
  return ⟨⟨C'.syndrome n αs gCorr.u, C'.mulVecBlocks n (pOuts.map (·.v)), gCorr.delta,
      C'.mulVecBlocks n (pOuts.map (·.w))⟩,
    pOuts.map (·.senderView), pOuts.map (·.receiverView)⟩

/-- Distributional agreement of `F.wordLayer2Run C n` with `C.blocks n` parallel `spvoleExec`
trees compressed by `C.parityCheckMatrixAt n (F.d n)`. -/
theorem eval_wordLayer2Run_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (αs : List (List Bool)) (gCorr : VOLECorrelation (F.R.Carrier n) (C.blocks n)) :
    let α := fun i : Fin (C.blocks n) => BitString.ofList (F.d n) (αs.getD i [])
    let H := C.parityCheckMatrixAt n (F.d n)
    ProbComp.eval (F.wordLayer2Run C n αs (F.R.encodeVOLECorr n gCorr)) =
      (ProbComp.eval (OracleComp.pi fun i => spvoleExec (F.toSPVOLEFamily.fixedGen n)
          (F.toSPVOLEFamily.leafEquiv n) (F.otFam.ot n) (gCorr.w i) (α i) (gCorr.u i)
          (gCorr.v i))).map fun p =>
        WordLayer2Out.mk
          (F.R.encodeVOLECorr n ⟨H *ᵥ regularSparseVec α gCorr.u,
            H *ᵥ packBlocks (fun i => (p i).v), gCorr.delta,
            H *ᵥ packBlocks (fun i => (p i).w)⟩)
          (List.ofFn fun i => F.toSPVOLEFamily.encodeSenderView n (p i).senderView)
          (List.ofFn fun i => F.toSPVOLEFamily.encodeReceiverView n (p i).receiverView) := by
  intro α H
  simp only [wordLayer2Run, ProbComp.eval_bind, ProbComp.eval_pure, BitRingFamily.encodeVOLECorr]
  rw [Game.eval_mapM_range_eq_pi_map _ _ (F.encodeExecOut n) fun i => by
        simpa only [α, BitRingFamily.getD_encodeVec, F.R.decodeElem_encodeElem] using
          F.eval_wordSpvoleExec_eq n (F.R.encodeElem n (gCorr.w i)) (αs.getD i.val [])
            (F.R.encodeElem n (gCorr.u i)) (F.R.encodeElem n (gCorr.v i)),
    PMF.bind_map, PMF.map]
  simp only [List.map_ofFn, Function.comp_def, encodeExecOut, SPVOLEFamily.encodeFieldVec,
    (C.withBlockDepth F.d).syndrome_of_raw_eq n (F.d n) rfl, F.R.decodeVec_encodeVec,
    (C.withBlockDepth F.d).mulVecBlocks_eq_mulVec_packBlocks n]
  rfl

/-- Uniform strict-PPT certificate for `F.wordLayer2Run C`. -/
theorem isPPTOn_wordLayer2Run {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd (encList encBits) encWordVOLECorr)) encWordLayer2Out
      fun (n, αs, gCorr) => F.wordLayer2Run C n αs gCorr := by
  have := hC.withBlockDepth hF.toSPVOLE.ot.d hF.toSPVOLE.twoPowD
  have := isPPTOn_wordSpvoleExec hF
  realize_ppt [wordLayer2Run]

end ExecSPVOLEFamily

/-- Valid Layer-1 base-VOLE sampler interface paired with its word-level realization for shared
multi-tree SPVOLE Layer-2 hybrid discharge. -/
structure MultiTreeLayer1 (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) where
  /-- Auxiliary Layer-1 output/transcript type at security parameter `n`. -/
  Aux : ℕ → Type
  /-- Encoding of `Aux n` into bit words. -/
  encAux : ∀ n, Aux n → List Bool
  /-- Mathematical Layer-1 sampler producing `(aux, Δ, uBase, vBase, wBase)`. -/
  sample : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n))
  /-- Word-level realization of `sample`. -/
  wordSample : ℕ → ProbComp WordLayer1Out
  /-- Exact distributional agreement between `wordSample` and `encodeLayer1Out ∘ sample`. -/
  eval_wordSample_eq : ∀ n, ProbComp.eval (wordSample n) =
    (ProbComp.eval (sample n)).map (encodeLayer1Out F.R n (encAux n))
  /-- Support validity of Layer-1 base correlations (`wBase i = uBase i * delta + vBase i`). -/
  valid : ∀ n l1, l1 ∈ (ProbComp.eval (sample n)).support →
    ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i

/-- Uniform strict-PPT efficiency predicate for a `MultiTreeLayer1` sampler. -/
structure MultiTreeLayer1.IsEfficient {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (L1 : MultiTreeLayer1 F C) : Prop where
  /-- `wordSample` is uniform strict-PPT on unary `n`. -/
  wordSample : IsPPTOn encUnary encWordLayer1Out L1.wordSample

end ExecSPVOLE

/-! ## 3. Uniform Bit Decompositions and `bitVecRingFamilyOf id` -/

section UniformBitDecompSection

/-- Uniform growing family of additive bit decompositions `RingBitDecomp (R.Carrier n) (d n)`
paired with word-level basis and decomposition functions. -/
structure UniformBitDecomp (R : BitRingFamily) where
  /-- Decomposition width `d n`. -/
  d : ℕ → ℕ
  /-- Per-parameter additive bit decomposition `RingBitDecomp (R.Carrier n) (d n)`. -/
  bd : ∀ n, RingBitDecomp (R.Carrier n) (d n)
  /-- Word-level basis list matching `(bd n).pow2`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Word-level bit decomposition matching `(bd n).bits`. -/
  wordBits : ℕ → List Bool → List Bool
  /-- Agreement of `wordPow2` with `(bd n).pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (bd n).pow2
  /-- Agreement of `wordBits` with `(bd n).bits` on canonical ring words. -/
  wordBits_eq : ∀ n (x : R.Carrier n),
    wordBits n (R.encodeElem n x) = List.ofFn ((bd n).bits x)

/-- Polynomial-time computability bundle for a `UniformBitDecomp`. -/
structure UniformBitDecomp.IsEfficient {R : BitRingFamily} (U : UniformBitDecomp R) : Prop where
  /-- `d` is unary-polytime computable. -/
  d : ComputableInPolyTime U.d encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime U.wordPow2 encUnary (encList encBits)
  /-- `wordBits` is polytime computable. -/
  wordBits : ComputableInPolyTime (fun p : ℕ × List Bool => U.wordBits p.1 p.2)
    (encProd encUnary encBits) encBits

/-- Canonical coordinate `𝔽₂`-basis bit decomposition on `bitVecRingFamilyOf id` (`d n = n`,
basis `fun i => Pi.single i (1 : ZMod 2)`). -/
@[expose] def bitVecBitDecomp : UniformBitDecomp (bitVecRingFamilyOf id) where
  d n := n
  bd n :=
    { pow2 := fun i => Pi.single i (1 : ZMod 2)
      bits := fun x => (bitVecRingFamilyOf id).equiv n x
      sum_bits := fun (x : Fin n → ZMod 2) => funext fun (j : Fin n) => by
        change (∑ i : Fin n,
          (if BitString.bitEquiv (x i) then Pi.single i (1 : ZMod 2)
            else (0 : Fin n → ZMod 2))) j = x j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · have hx : x j = BitString.bitEquiv.symm (BitString.bitEquiv (x j)) :=
            (BitString.bitEquiv.symm_apply_apply (x j)).symm
          cases h : BitString.bitEquiv (x j) <;> (rw [h] at hx; simp [hx])
        · intro i _ hij
          split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ _) h }
  wordPow2 n := BitString.listSingles n
  wordBits n w := BitString.listRow n 0 w
  wordPow2_eq n := (bitVecRingFamilyOf_encodeVec_single id n).symm
  wordBits_eq n x := by
    simp only [BitRingFamily.encodeElem, bitVecRingFamilyOf, BitString.listRow_zero,
      BitString.ofList_ofFn]
    rfl

/-- `bitVecBitDecomp` has polynomial-time width, basis, and bit-extraction functions. -/
theorem bitVecBitDecomp_isEfficient : bitVecBitDecomp.IsEfficient where
  d := by unfold bitVecBitDecomp; polytime
  wordPow2 := by unfold bitVecBitDecomp; polytime
  wordBits := by unfold bitVecBitDecomp; polytime

end UniformBitDecompSection

end Cslib.Crypto.Protocols.VOLE
