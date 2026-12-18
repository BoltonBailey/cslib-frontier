/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Primal-to-dual LPN reduction with regular noise

Reduces the dual LPN (syndrome decoding) assumption of `CslibFrontier.Crypto.Computational.DualLPN`
to primal LPN over finite rings and over `𝔽₂` with regular weight-`t` noise
([BoyleCouteauGilboaIshaiKohlScholl2019], §3.3, Definitions 6 and 7, Remarks 8 and 9, pp. 15–16 of
the full version `hal-03373123v1`).

1. **Generic finite-ring reduction:** for any finite commutative ring `F` and matrices
   `H : Matrix (Fin m) (Fin N) F`, `A : Matrix (Fin N) (Fin k) F` with `H * A = 0` and surjective
   `H.mulVec`, multiplying by `H` cancels `A *ᵥ s` (`primal_to_dual_lpn_eq`) and preserves the
   uniform distribution (`surjective_mulVec_map_uniform`), giving an exact `1:1` distinguishing
   advantage identity (`advantage_dualLPN_eq_primal_pmf`, `advantage_dualLPN_eq_primal`) via
   `dualLPNOfPrimalDistinguisher`.
2. **Word-level regular-noise reduction:** bridges `RegularCode` to its parity-check matrix
   `RegularCode.parityCheckMatrix` and polynomial-time word-level product `RegularCode.mulVecWord`,
   introduces `PrimalRegularCode` and the regular-noise primal LPN assumption
   `PrimalRegularCode.PrimalLPN`, certifies the word-level reduction distinguisher
   `dualLPNWordOfPrimalDistinguisher` (`isPPT_dualLPNWordOfPrimalDistinguisher`,
   `exists_withinDistinguisherControl_dualLPNWordOfPrimal`), and proves both finite-control
   (`exists_indistinguishableWithin_dualLPN_of_primal`) and asymptotic
   (`PrimalRegularCode.PrimalLPN.dualLPN`) transfers from primal LPN to `RegularCode.DualLPN`.

## Main definitions

* `Cslib.Crypto.dualLPNOfPrimalDistinguisher`: generic finite-ring reduction distinguisher mapping
  a primal LPN challenge `y` to `H *ᵥ y`.
* `Cslib.Crypto.RegularCode.errorLen`: total error length `blocks n * 2 ^ blockDepth n`.
* `Cslib.Crypto.RegularCode.parityCheckMatrix`: the `𝔽₂` parity-check matrix of a `RegularCode`.
* `Cslib.Crypto.RegularCode.mulVecWord`: word-level matrix-vector multiplication `H *ᵥ y`.
* `Cslib.Crypto.regularErrorVec`, `Cslib.Crypto.regularErrorWord`: typed and word-level regular
  weight-`t` binary error vectors.
* `Cslib.Crypto.PrimalRegularCode`, `Cslib.Crypto.PrimalRegularCode.genMatrix`,
  `Cslib.Crypto.PrimalRegularCode.IsEfficient`, `Cslib.Crypto.PrimalRegularCode.genMulVecWord`,
  `Cslib.Crypto.PrimalRegularCode.primalSample`, `Cslib.Crypto.PrimalRegularCode.PrimalLPN`:
  primal LPN code family with orthogonal surjective parity-check matrix, efficiency predicate,
  primal sample distribution, and regular-noise primal LPN assumption.
* `Cslib.Crypto.dualLPNWordOfPrimalDistinguisher`: word-level reduction distinguisher wrapping
  `dualLPNOfPrimalDistinguisher`.

## Main results

* `Cslib.Crypto.surjective_mulVec_map_uniform`, `Cslib.Crypto.primal_to_dual_lpn_eq`,
  `Cslib.Crypto.advantage_dualLPN_eq_primal_pmf`, `Cslib.Crypto.advantage_dualLPN_eq_primal`:
  finite-ring surjective pushforward, syndrome cancellation, and exact `1:1` advantage identity.
* `Cslib.Crypto.RegularCode.mulVecWord_eq_ofFn`,
  `Cslib.Crypto.RegularCode.IsEfficient.mulVecWord`: algebraic correctness and polynomial-time
  efficiency of `RegularCode.mulVecWord`.
* `Cslib.Crypto.dualLPNWordOfPrimalDistinguisher_eq_mulVecWord`,
  `Cslib.Crypto.isPPT_dualLPNWordOfPrimalDistinguisher`,
  `Cslib.Crypto.advantage_dualLPNWordOfPrimal_eq`,
  `Cslib.Crypto.exists_withinDistinguisherControl_dualLPNWordOfPrimal`,
  `Cslib.Crypto.exists_indistinguishableWithin_dualLPN_of_primal`,
  `Cslib.Crypto.PrimalRegularCode.PrimalLPN.dualLPN`: specification, strict-PPT efficiency, exact
  `1:1` advantage identity, finite-control transfer, and asymptotic primal-to-dual LPN reduction.

## Relation to the source

Definition 6 of [BoyleCouteauGilboaIshaiKohlScholl2019] (§3.3, p. 15 of HAL `hal-03373123v1`)
parameterizes primal LPN by a noise family `D` and a code generator `C` that samples `A ← C` and
passes `A` to the distinguisher. `PrimalRegularCode.PrimalLPN` specializes to a fixed public
generator matrix `genCol` with an orthogonal surjective parity-check matrix
`toRegularCode.parityCheckMatrix`, regular weight-`t` binary noise with block length
`2 ^ blockDepth n` (Remark 9, p. 16), and uniform strict PPT distinguishers without advice,
matching `RegularCode.DualLPN`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3.3 (Definitions 6 and 7, Remarks 8 and 9, pp. 15–16 of the full version
  `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto

open Cslib Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators Matrix NNReal

/-! ### Generic finite-ring primal-to-dual LPN reduction -/

section GenericRing

/-- Multiplication by a surjective matrix preserves the uniform distribution on finite vectors. -/
theorem surjective_mulVec_map_uniform {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m N : ℕ} (H : Matrix (Fin m) (Fin N) F) (hH : Function.Surjective H.mulVec) :
    (PMF.uniformOfFintype (Fin N → F)).map H.mulVec = PMF.uniformOfFintype (Fin m → F) :=
  PMF.uniformOfFintype_map_addHom H.mulVecLin.toAddMonoidHom hH

/-- **Primal-to-dual syndrome identity:** when `H * A = 0`, multiplying `A *ᵥ s + e` by `H`
cancels the secret term `A *ᵥ s` and leaves the syndrome `H *ᵥ e`. -/
theorem primal_to_dual_lpn_eq {F : Type} [CommRing F] {m N k : ℕ}
    (H : Matrix (Fin m) (Fin N) F) (A : Matrix (Fin N) (Fin k) F) (hHA : H * A = 0)
    (s : Fin k → F) (e : Fin N → F) :
    H *ᵥ (A *ᵥ s + e) = H *ᵥ e := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hHA, Matrix.zero_mulVec, zero_add]

/-- Reduction distinguisher against primal LPN from a dual LPN distinguisher `D`: applies the
parity-check matrix `H` to the challenge vector `y` and forwards `H *ᵥ y` to `D`. -/
@[expose] def dualLPNOfPrimalDistinguisher {F : Type} [CommRing F] {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) F) (D : (Fin m → F) → ProbComp Bool) (y : Fin N → F) :
    ProbComp Bool :=
  D (H *ᵥ y)

/-- **Exact `1:1` finite-ring primal-to-dual advantage identity (PMF noise law):** when `H * A = 0`
and `H.mulVec` is surjective, the dual LPN advantage of `D` under any noise distribution `eLaw`
equals the primal LPN advantage of `dualLPNOfPrimalDistinguisher H D`. -/
theorem advantage_dualLPN_eq_primal_pmf {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m N k : ℕ} (H : Matrix (Fin m) (Fin N) F) (A : Matrix (Fin N) (Fin k) F)
    (hHA : H * A = 0) (hH : Function.Surjective H.mulVec)
    (eLaw : PMF (Fin N → F)) (D : (Fin m → F) → ProbComp Bool) :
    Game.advantage (eLaw.bind fun e => ProbComp.eval (D (H *ᵥ e)))
        (ProbComp.eval (ProbComp.uniform (Fin m → F) >>= D)) =
      Game.advantage
        ((PMF.uniformOfFintype (Fin k → F)).bind fun s =>
          eLaw.bind fun e => ProbComp.eval (dualLPNOfPrimalDistinguisher H D (A *ᵥ s + e)))
        (ProbComp.eval (ProbComp.uniform (Fin N → F) >>= dualLPNOfPrimalDistinguisher H D)) := by
  have hL :
      (eLaw.bind fun e => ProbComp.eval (D (H *ᵥ e))) =
        (PMF.uniformOfFintype (Fin k → F)).bind fun s =>
          eLaw.bind fun e => ProbComp.eval (dualLPNOfPrimalDistinguisher H D (A *ᵥ s + e)) := by
    simp only [dualLPNOfPrimalDistinguisher, primal_to_dual_lpn_eq H A hHA, PMF.bind_const]
  have hR :
      ProbComp.eval (ProbComp.uniform (Fin m → F) >>= D) =
        ProbComp.eval (ProbComp.uniform (Fin N → F) >>= dualLPNOfPrimalDistinguisher H D) := by
    simp only [dualLPNOfPrimalDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← surjective_mulVec_map_uniform H hH, PMF.bind_map]
    rfl
  rw [hL, hR]

/-- **Exact `1:1` finite-ring primal-to-dual advantage identity (`ProbComp` noise sampler):** when
`H * A = 0` and `H.mulVec` is surjective, the dual LPN advantage of `D` under `eDist` equals the
primal LPN advantage of `dualLPNOfPrimalDistinguisher H D`. -/
theorem advantage_dualLPN_eq_primal {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m N k : ℕ} (H : Matrix (Fin m) (Fin N) F) (A : Matrix (Fin N) (Fin k) F)
    (hHA : H * A = 0) (hH : Function.Surjective H.mulVec)
    (eDist : ProbComp (Fin N → F)) (D : (Fin m → F) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (eDist >>= fun e => D (H *ᵥ e)))
        (ProbComp.eval (ProbComp.uniform (Fin m → F) >>= D)) =
      Game.advantage
        (ProbComp.eval do
          let s ← ProbComp.uniform (Fin k → F)
          let e ← eDist
          dualLPNOfPrimalDistinguisher H D (A *ᵥ s + e))
        (ProbComp.eval (ProbComp.uniform (Fin N → F) >>= dualLPNOfPrimalDistinguisher H D)) := by
  simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using
    advantage_dualLPN_eq_primal_pmf H A hHA hH (ProbComp.eval eDist) D

end GenericRing

/-! ### Word-level regular-noise parity-check matrix and primal LPN reduction -/

namespace RegularCode

/-- Total length `t * 2 ^ d` of a regular binary error vector for `C` at security parameter `n`. -/
abbrev errorLen (C : RegularCode) (n : ℕ) : ℕ :=
  C.blocks n * 2 ^ C.blockDepth n

/-- The `𝔽₂` parity-check matrix `H : Matrix (Fin (C.length n)) (Fin (C.errorLen n)) (ZMod 2)`
whose column at `(j, r)` (under `finProdFinEquiv` and `BitString.equivFin`) is `C.column n j x`. -/
@[expose] def parityCheckMatrix (C : RegularCode) (n : ℕ) :
    Matrix (Fin (C.length n)) (Fin (C.errorLen n)) (ZMod 2) :=
  fun i idx =>
    let p := finProdFinEquiv.symm idx
    let x := List.ofFn ((BitString.equivFin (C.blockDepth n)).symm p.2)
    BitString.bitEquiv.symm ((C.column n p.1.val x).getD i.val false)

/-- Word-level matrix-vector product `H *ᵥ y` for `C`, XORing every column `(j, x)` whose bit in
`y` is `true` in `finProdFinEquiv` / `BitString.enumList` order. -/
@[expose] def mulVecWord (C : RegularCode) (n : ℕ) (y : List Bool) : List Bool :=
  let cols :=
    (List.range (C.blocks n)).flatMap fun j =>
      (BitString.enumList (C.blockDepth n)).map fun x => C.column n j x
  BitString.listXor (C.length n)
    (cols.zipIdx.map fun p => if y.getD p.2 false then p.1 else [])

private theorem finProdFinEquiv_eq_mk {a b : ℕ} (i : Fin a) (j : Fin b)
    (h : i.val * b + j.val < a * b) :
    (⟨i.val * b + j.val, h⟩ : Fin (a * b)) = finProdFinEquiv (i, j) := by
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  rw [Nat.mul_comm, Nat.add_comm]

private theorem cols_eq_ofFn (C : RegularCode) (n : ℕ) :
    ((List.range (C.blocks n)).flatMap fun j =>
      (BitString.enumList (C.blockDepth n)).map fun x => C.column n j x) =
    List.ofFn fun idx : Fin (C.errorLen n) =>
      let p := finProdFinEquiv.symm idx
      C.column n p.1.val (List.ofFn ((BitString.equivFin (C.blockDepth n)).symm p.2)) := by
  rw [List.ofFn_mul, List.flatMap]
  have hrange : List.range (C.blocks n) = List.ofFn fun j : Fin (C.blocks n) => j.val := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hrange, List.map_ofFn]
  congr 1
  congr 1
  funext j
  rw [Function.comp_apply, BitString.enumList_eq_ofFn, List.map_ofFn]
  congr 1
  funext r
  simp only [Function.comp_apply, finProdFinEquiv_eq_mk, Equiv.symm_apply_apply]

/-- `C.mulVecWord n y` computes the exact `𝔽₂` matrix-vector product `C.parityCheckMatrix n *ᵥ v`
where `v` decodes the first `C.errorLen n` bits of `y` (padding missing bits with `0`). -/
theorem mulVecWord_eq_ofFn (C : RegularCode) (n : ℕ) (y : List Bool) :
    C.mulVecWord n y =
      List.ofFn fun i : Fin (C.length n) =>
        BitString.bitEquiv
          ((C.parityCheckMatrix n *ᵥ
            fun idx : Fin (C.errorLen n) => BitString.bitEquiv.symm (y.getD idx.val false)) i) := by
  dsimp only [mulVecWord]
  rw [cols_eq_ofFn]
  have hzip :
      ((List.ofFn fun idx : Fin (C.errorLen n) =>
          let p := finProdFinEquiv.symm idx
          C.column n p.1.val
            (List.ofFn ((BitString.equivFin (C.blockDepth n)).symm p.2))).zipIdx.map
          fun q => if y.getD q.2 false then q.1 else []) =
        List.ofFn fun idx : Fin (C.errorLen n) =>
          let p := finProdFinEquiv.symm idx
          if y.getD idx.val false then
            C.column n p.1.val (List.ofFn ((BitString.equivFin (C.blockDepth n)).symm p.2))
          else [] := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.length_map, List.length_zipIdx, List.length_ofFn] at hk
    simp [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn]
  rw [hzip, BitString.listXor_eq_ofFn_sum]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, parityCheckMatrix, Finset.sum_apply,
    BitString.ofList, List.getD_eq_getElem?_getD]
  refine Finset.sum_congr rfl fun idx _ => ?_
  cases hy : y[idx.val]?.getD false
  · simp [Bool.mul_eq_and, Bool.zero_eq_false]
  · simp

/-- For an efficient `RegularCode` with polynomially bounded block length `2 ^ C.blockDepth n`,
`C.mulVecWord` is computable in deterministic polynomial time. -/
@[fun_prop]
theorem IsEfficient.mulVecWord {C : RegularCode} (hC : C.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    ComputableInPolyTime (fun p : ℕ × List Bool => C.mulVecWord p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hfst : PolyBounded (fun p : ℕ × List Bool =>
      (encProd encUnary encBits p).length) Prod.fst :=
    ⟨id, PolynomiallyBounded.id, fun p => by
      simp only [id_eq, length_encProd, encUnary_apply, List.length_replicate]
      omega⟩
  have henum : ComputableInPolyTime
      (fun p : ℕ × List Bool => BitString.enumList (C.blockDepth p.1))
      (encProd encUnary encBits) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded
      (hC.blockDepth.comp (ComputableInPolyTime.fst' .id'))
      ((PolyBounded.of_polynomiallyBounded id hblockLen).comp hfst)
  have hcols : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (C.blocks p.1)).flatMap fun j =>
          (BitString.enumList (C.blockDepth p.1)).map fun x => C.column p.1 j x)
      (encProd encUnary encBits) (encList encBits) := by
    have ⟨_, _, _, _⟩ := hC
    refine ComputableInPolyTime.flatMapWithInput (by realize_ppt) ?_
    have _ := henum.comp (ComputableInPolyTime.fst' (enc₂ := encUnary) .id')
    realize_ppt
  have _ := hC.length
  realize_ppt [RegularCode.mulVecWord]

end RegularCode

/-- Typed regular weight-`t` binary error vector in `Fin (t * 2 ^ d) → ZMod 2` with a single `1`
in each block `j : Fin t` at position `BitString.equivFin d (offsets j)`. -/
@[expose] def regularErrorVec {t d : ℕ} (offsets : Fin t → BitString d) :
    Fin (t * 2 ^ d) → ZMod 2 :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if BitString.equivFin d (offsets p.1) = p.2 then 1 else 0

/-- Word-level regular weight-`t` binary error vector of length `offsets.length * 2 ^ d`, placing
`true` at position `x` in each block `x ∈ offsets` in `BitString.enumList d` order. -/
@[expose] def regularErrorWord (d : ℕ) (offsets : List (List Bool)) : List Bool :=
  offsets.flatMap fun x => (BitString.enumList d).map fun y => decide (y = x)

private theorem regularErrorWord_eq_ofFn {t d : ℕ} (offsets : Fin t → BitString d) :
    regularErrorWord d ((List.ofFn offsets).map List.ofFn) =
      List.ofFn fun idx : Fin (t * 2 ^ d) => BitString.bitEquiv (regularErrorVec offsets idx) := by
  dsimp only [regularErrorWord]
  rw [List.map_ofFn, List.ofFn_mul, List.flatMap, List.map_ofFn]
  congr 1
  congr 1
  funext j
  rw [Function.comp_apply, Function.comp_apply, BitString.enumList_eq_ofFn, List.map_ofFn]
  congr 1
  funext r
  simp only [Function.comp_apply, regularErrorVec, RegularCode.finProdFinEquiv_eq_mk,
    Equiv.symm_apply_apply, List.ofFn_inj]
  by_cases h : BitString.equivFin d (offsets j) = r
  · have hr : (BitString.equivFin d).symm r = offsets j := by
      rw [← h, Equiv.symm_apply_apply]
    simp [h, hr, Bool.one_eq_true]
  · have hr : (BitString.equivFin d).symm r ≠ offsets j := fun heq =>
      h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, hr, Bool.zero_eq_false]

private theorem parityCheckMatrix_mulVec_regularErrorVec (C : RegularCode) (n : ℕ)
    (offsets : Fin (C.blocks n) → BitString (C.blockDepth n)) :
    (List.ofFn fun i : Fin (C.length n) =>
      BitString.bitEquiv ((C.parityCheckMatrix n *ᵥ regularErrorVec offsets) i)) =
      C.syndrome n ((List.ofFn offsets).map List.ofFn) := by
  rw [List.map_ofFn]
  change _ = C.syndrome n (List.ofFn fun j => List.ofFn (offsets j))
  rw [C.syndrome_ofFn]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (BitString.equivFin (C.blockDepth n) (offsets j))]
  · simp [RegularCode.parityCheckMatrix, regularErrorVec]
  · intro r _ hr
    simp [regularErrorVec, Ne.symm hr]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- A public binary primal LPN code family equipped with a dual regular parity-check code
`toRegularCode` satisfying `H * A = 0` and surjectivity of `H.mulVec`. -/
structure PrimalRegularCode extends RegularCode where
  /-- The secret dimension `k` at security parameter `n`. -/
  secretLen : ℕ → ℕ
  /-- `genCol n j` is the `j`-th column of the generator matrix `A`, a word of length
  `errorLen n`. -/
  genCol : ℕ → ℕ → List Bool
  /-- Orthogonality `H * A = 0` between the parity-check matrix and generator matrix. -/
  parityCheck_mul_gen : ∀ n,
    toRegularCode.parityCheckMatrix n *
      Matrix.of (fun (i : Fin (toRegularCode.errorLen n)) (j : Fin (secretLen n)) =>
        BitString.bitEquiv.symm ((genCol n j.val).getD i.val false)) = 0
  /-- Surjectivity of `H.mulVec`, ensuring `H *ᵥ u` is uniform when `u` is uniform. -/
  surjective_parityCheck : ∀ n,
    Function.Surjective (toRegularCode.parityCheckMatrix n).mulVec

namespace PrimalRegularCode

variable (P : PrimalRegularCode)

/-- The `𝔽₂` generator matrix `A : Matrix (Fin (P.errorLen n)) (Fin (P.secretLen n)) (ZMod 2)`
whose `j`-th column is decoded from `P.genCol n j`. -/
@[expose] def genMatrix (n : ℕ) :
    Matrix (Fin (P.errorLen n)) (Fin (P.secretLen n)) (ZMod 2) :=
  fun i j => BitString.bitEquiv.symm ((P.genCol n j.val).getD i.val false)

/-- Efficiency predicate for `PrimalRegularCode`: the underlying regular code, secret dimension,
and generator columns are all computable in deterministic polynomial time. -/
structure IsEfficient : Prop where
  /-- The underlying regular parity-check code is efficient. -/
  toRegular : P.toRegularCode.IsEfficient
  /-- The secret dimension schedule is computable in polynomial time. -/
  secretLen : ComputableInPolyTime P.secretLen encUnary encUnary
  /-- The generator matrix columns are computable in polynomial time. -/
  genCol : ComputableInPolyTime (fun p : ℕ × ℕ => P.genCol p.1 p.2)
    (encProd encUnary encUnary) encBits

/-- Word-level matrix-vector product `A *ᵥ s` at width `P.errorLen n`. -/
@[expose] def genMulVecWord (n : ℕ) (s : List Bool) : List Bool :=
  BitString.listXor (P.errorLen n)
    ((List.range (P.secretLen n)).map fun j => if s.getD j false then P.genCol n j else [])

private theorem genMulVecWord_eq_ofFn (n : ℕ) (s : Fin (P.secretLen n) → ZMod 2) :
    P.genMulVecWord n (List.ofFn fun j => BitString.bitEquiv (s j)) =
      List.ofFn fun idx : Fin (P.errorLen n) =>
        BitString.bitEquiv ((P.genMatrix n *ᵥ s) idx) := by
  dsimp only [genMulVecWord]
  have hmap :
      ((List.range (P.secretLen n)).map fun j =>
          if (List.ofFn fun k => BitString.bitEquiv (s k)).getD j false then P.genCol n j else []) =
        List.ofFn fun j : Fin (P.secretLen n) =>
          if BitString.bitEquiv (s j) then P.genCol n j.val else [] := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]
  rw [hmap, BitString.listXor_eq_ofFn_sum]
  congr 1
  funext idx
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, genMatrix, Finset.sum_apply,
    BitString.ofList, List.getD_eq_getElem?_getD]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hs : BitString.bitEquiv (s j) <;>
    simp [Bool.mul_eq_and]

/-- Sample a regular-noise primal LPN instance `A *ᵥ s + e` as a bit word of length `P.errorLen n`:
draw a uniform secret `s` of length `P.secretLen n` and `P.blocks n` independent uniform block
offsets of depth `P.blockDepth n`. -/
@[expose] noncomputable def primalSample (n : ℕ) : ProbComp (List Bool) := do
  let s ← BitString.sampleList (P.secretLen n)
  let offsets ← OracleComp.replicate (P.blocks n) (BitString.sampleList (P.blockDepth n))
  return BitString.listXor (P.errorLen n)
    [P.genMulVecWord n s, regularErrorWord (P.blockDepth n) offsets]

/-- **Primal LPN with regular noise** for the code `P`
([BoyleCouteauGilboaIshaiKohlScholl2019], §3.3, Definition 6, p. 15, and Remark 9, p. 16, of the
full version `hal-03373123v1`): `A *ᵥ s + e` for a uniform secret `s` and uniform regular error `e`
is computationally indistinguishable from a uniform word of length `P.errorLen n`, for uniform
strict PPT distinguishers. The code is a fixed public family (the deterministic case of the
source's code generator) with an explicit orthogonal surjective parity-check matrix; see the module
documentation for the comparison with the source. -/
@[expose] def PrimalLPN : Prop :=
  ComputationallyIndistinguishable (fun n => ProbComp.eval (P.primalSample n))
    (fun n => BitString.uniformList (P.errorLen n))

end PrimalRegularCode

private theorem uniformList_eq_map_zmod (m : ℕ) :
    BitString.uniformList m =
      (PMF.uniformOfFintype (Fin m → ZMod 2)).map
        fun v => List.ofFn fun i => BitString.bitEquiv (v i) := by
  rw [BitString.uniformList]
  relabel_uniform (Equiv.piCongrRight fun _ : Fin m => BitString.bitEquiv.toEquiv)

private theorem eval_primalSample (P : PrimalRegularCode) (n : ℕ) :
    ProbComp.eval (P.primalSample n) =
      (PMF.uniformOfFintype (Fin (P.secretLen n) → ZMod 2)).bind fun s =>
        (PMF.uniformOfFintype (Fin (P.blocks n) → BitString (P.blockDepth n))).map fun offsets =>
          List.ofFn fun idx : Fin (P.errorLen n) =>
            BitString.bitEquiv ((P.genMatrix n *ᵥ s + regularErrorVec offsets) idx) := by
  simp only [PrimalRegularCode.primalSample, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_replicate_sampleList, ProbComp.eval_pure, uniformList_eq_map_zmod, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun s => ?_)
  change (PMF.uniformOfFintype (Fin (P.blocks n) → BitString (P.blockDepth n))).bind _ =
    (PMF.uniformOfFintype (Fin (P.blocks n) → BitString (P.blockDepth n))).bind _
  refine congrArg _ (funext fun offsets => congrArg PMF.pure ?_)
  rw [P.genMulVecWord_eq_ofFn n s, regularErrorWord_eq_ofFn offsets, BitString.listXor_pair,
    BitString.ofList_ofFn, BitString.ofList_ofFn]
  congr 1
  funext idx
  simp only [Pi.add_apply, map_add]

/-- Word-level primal-to-dual LPN reduction distinguisher: decodes the input word `word` to
`Fin (C.errorLen n) → ZMod 2` and directly invokes `dualLPNOfPrimalDistinguisher` with
`C.parityCheckMatrix n`. -/
noncomputable def dualLPNWordOfPrimalDistinguisher (C : RegularCode)
    (adversary : Distinguisher) : Distinguisher :=
  fun n word =>
    dualLPNOfPrimalDistinguisher (C.parityCheckMatrix n)
      (fun v => adversary n (List.ofFn fun i => BitString.bitEquiv (v i)))
      (fun idx => BitString.bitEquiv.symm (word.getD idx.val false))

/-- Pointwise equality between `dualLPNWordOfPrimalDistinguisher` and feeding `C.mulVecWord n word`
to `adversary`. -/
theorem dualLPNWordOfPrimalDistinguisher_eq_mulVecWord (C : RegularCode)
    (adversary : Distinguisher) (n : ℕ) (word : List Bool) :
    dualLPNWordOfPrimalDistinguisher C adversary n word = adversary n (C.mulVecWord n word) := by
  rw [dualLPNWordOfPrimalDistinguisher, dualLPNOfPrimalDistinguisher, C.mulVecWord_eq_ofFn n word]

/-- `dualLPNWordOfPrimalDistinguisher C adversary` is uniform strict PPT whenever `C` is efficient,
`2 ^ C.blockDepth n` is polynomially bounded, and `adversary` is uniform strict PPT. -/
theorem isPPT_dualLPNWordOfPrimalDistinguisher {C : RegularCode} (hC : C.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (dualLPNWordOfPrimalDistinguisher C adversary) := by
  have hmul : IsPPT encBool (fun n word => adversary n (C.mulVecWord n word)) := by
    have _ := hC.mulVecWord hblockLen
    have _ := hadversary.on
    realize_ppt
  exact hmul.congr fun n word => by
    rw [dualLPNWordOfPrimalDistinguisher_eq_mulVecWord]

/-- **Exact `1:1` word-level regular primal-to-dual advantage identity:** the dual LPN advantage of
`adversary` against `P.toRegularCode` equals the primal LPN advantage of
`dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary` against `P`. -/
theorem advantage_dualLPNWordOfPrimal_eq (P : PrimalRegularCode)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (P.toRegularCode.syndromeSample n)) (adversary n))
        (distinguishingGame (BitString.uniformList (P.length n)) (adversary n)) =
      Game.advantage
        (distinguishingGame (ProbComp.eval (P.primalSample n))
          (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary n))
        (distinguishingGame (BitString.uniformList (P.errorLen n))
          (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary n)) := by
  let eLaw : PMF (Fin (P.errorLen n) → ZMod 2) :=
    (PMF.uniformOfFintype (Fin (P.blocks n) → BitString (P.blockDepth n))).map regularErrorVec
  let D : (Fin (P.length n) → ZMod 2) → ProbComp Bool :=
    fun v => adversary n (List.ofFn fun i => BitString.bitEquiv (v i))
  have hdec (v : Fin (P.errorLen n) → ZMod 2) :
      dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary n
          (List.ofFn fun idx => BitString.bitEquiv (v idx)) =
        dualLPNOfPrimalDistinguisher (P.toRegularCode.parityCheckMatrix n) D v := by
    dsimp only [dualLPNWordOfPrimalDistinguisher, dualLPNOfPrimalDistinguisher, D]
    congr 2
    funext idx
    simp [List.getD_eq_getElem?_getD]
  have hL1 :
      distinguishingGame (ProbComp.eval (P.toRegularCode.syndromeSample n)) (adversary n) =
        eLaw.bind fun e => ProbComp.eval (D (P.toRegularCode.parityCheckMatrix n *ᵥ e)) := by
    simp only [distinguishingGame_eq_bind, RegularCode.syndromeSample,
      ProbComp.eval_replicate_sampleList, eLaw, D, pmf_norm]
    refine congrArg _ (funext fun offsets => ?_)
    rw [parityCheckMatrix_mulVec_regularErrorVec]
  have hL2 :
      distinguishingGame (BitString.uniformList (P.length n)) (adversary n) =
        ProbComp.eval (ProbComp.uniform (Fin (P.length n) → ZMod 2) >>= D) := by
    rw [distinguishingGame_eq_bind, uniformList_eq_map_zmod, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.bind_map]
    rfl
  have hR1 :
      distinguishingGame (ProbComp.eval (P.primalSample n))
          (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary n) =
        (PMF.uniformOfFintype (Fin (P.secretLen n) → ZMod 2)).bind fun s =>
          eLaw.bind fun e =>
            ProbComp.eval (dualLPNOfPrimalDistinguisher (P.toRegularCode.parityCheckMatrix n) D
              (P.genMatrix n *ᵥ s + e)) := by
    rw [distinguishingGame_eq_bind, eval_primalSample, PMF.monad_bind_eq_bind, PMF.bind_bind]
    refine congrArg _ (funext fun s => ?_)
    simp only [eLaw, PMF.bind_map, Function.comp_def, hdec]
  have hR2 :
      distinguishingGame (BitString.uniformList (P.errorLen n))
          (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary n) =
        ProbComp.eval (ProbComp.uniform (Fin (P.errorLen n) → ZMod 2) >>=
          dualLPNOfPrimalDistinguisher (P.toRegularCode.parityCheckMatrix n) D) := by
    rw [distinguishingGame_eq_bind, uniformList_eq_map_zmod, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    exact congrArg ProbComp.eval (hdec v)
  rw [hL1, hL2, hR1, hR2]
  exact advantage_dualLPN_eq_primal_pmf (P.toRegularCode.parityCheckMatrix n) (P.genMatrix n)
    (P.parityCheck_mul_gen n) (P.surjective_parityCheck n) eLaw D

/-- Adversary-independent finite-control lift for `dualLPNWordOfPrimalDistinguisher`. -/
theorem exists_withinDistinguisherControl_dualLPNWordOfPrimal {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (dualLPNWordOfPrimalDistinguisher C adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, -⟩ :=
    exists_withinDistinguisherControl_map (hC.mulVecWord hblockLen)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => (hprof n B adversary hB).congr ?_⟩
  rintro ⟨m, word⟩
  exact congrArg ProbComp.eval
    (dualLPNWordOfPrimalDistinguisher_eq_mulVecWord C adversary m word).symm

/-- Concrete finite-control primal-to-dual LPN transfer, with `(kGlue, sGlue, c, d)` independent
of `ε` and the input indistinguishability hypothesis. -/
theorem exists_indistinguishableWithin_dualLPN_of_primal {P : PrimalRegularCode}
    (hP : P.toRegularCode.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ P.blockDepth n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun adversary n => distinguishingGame (ProbComp.eval (P.primalSample n)) (adversary n))
          (fun adversary n => distinguishingGame (BitString.uniformList (P.errorLen n))
            (adversary n))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            distinguishingGame (ProbComp.eval (P.toRegularCode.syndromeSample n)) (adversary n))
          (fun adversary n =>
            distinguishingGame (BitString.uniformList (P.length n)) (adversary n))
          WithinDistinguisherControl
          (fun n B => ε n (prepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_dualLPNWordOfPrimal hP hblockLen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun hconc n B adversary hB => ?_⟩
  rw [advantage_dualLPNWordOfPrimal_eq P adversary n]
  exact hconc n (prepareControlProfile kGlue sGlue c d B)
    (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary) (hctrl n B adversary hB)

/-- **Asymptotic primal-to-dual LPN reduction:** for any `PrimalRegularCode` whose underlying
regular code is efficient with polynomially bounded block length `2 ^ P.blockDepth n`,
`P.PrimalLPN` implies `P.toRegularCode.DualLPN`
([BoyleCouteauGilboaIshaiKohlScholl2019], §3.3, Definitions 6 and 7, pp. 15–16 of HAL
`hal-03373123v1`). -/
theorem PrimalRegularCode.PrimalLPN.dualLPN {P : PrimalRegularCode}
    (hP : P.toRegularCode.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ P.blockDepth n)
    (hprimal : P.PrimalLPN) :
    P.toRegularCode.DualLPN := by
  intro adversary hadversary
  have hadv := hprimal (dualLPNWordOfPrimalDistinguisher P.toRegularCode adversary)
    (isPPT_dualLPNWordOfPrimalDistinguisher hP hblockLen hadversary)
  refine negligible_of_le hadv fun n => ?_
  exact (advantage_dualLPNWordOfPrimal_eq P adversary n).le

/-! ### Growing-parameter non-vacuity witness -/

private example :
    ∃ P : PrimalRegularCode,
      (∀ n, P.blocks n = n + 1 ∧ P.blockDepth n = 1 ∧ P.length n = n + 1 ∧
        P.secretLen n = n + 1) ∧
      P.IsEfficient ∧ PolynomiallyBounded fun n => 2 ^ P.blockDepth n := by
  let reg : RegularCode :=
    ⟨fun n => n + 1, fun _ => 1, fun n => n + 1, fun n j _ => BitString.listSingle (n + 1) j⟩
  let gcol (n k : ℕ) : List Bool := BitString.listXor ((n + 1) * 2)
    [BitString.listSingle ((n + 1) * 2) (2 * k), BitString.listSingle ((n + 1) * 2) (2 * k + 1)]
  have hH (n : ℕ) (i : Fin (reg.length n)) (j : Fin (reg.blocks n))
      (r : Fin (2 ^ reg.blockDepth n)) :
      reg.parityCheckMatrix n i (finProdFinEquiv (j, r)) = if i.val = j.val then 1 else 0 := by
    have hi : i.val < n + 1 := i.isLt
    simp only [RegularCode.parityCheckMatrix, Equiv.symm_apply_apply, reg, BitString.listSingle,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    by_cases hij : i.val = j.val <;> simp [hij, eq_comm]
  have hA (n : ℕ) (j : Fin (reg.blocks n)) (k : Fin (n + 1)) (r : Fin (2 ^ reg.blockDepth n)) :
      BitString.bitEquiv.symm ((gcol n k.val).getD (finProdFinEquiv (j, r)).val false) =
        if j.val = k.val then 1 else 0 := by
    have hlt : (finProdFinEquiv (j, r)).val < (n + 1) * 2 := (finProdFinEquiv (j, r)).isLt
    have hr : r.val < 2 := r.isLt
    have hv : (finProdFinEquiv (j, r)).val = r.val + 2 * j.val := rfl
    have hlt' : r.val + 2 * j.val < (n + 1) * 2 := hv ▸ hlt
    rw [BitString.getD_listXor_pair _ _ _ _ hlt]
    simp only [BitString.listSingle, List.getD_eq_getElem?_getD, List.getElem?_map, hv,
      List.getElem?_range hlt', Option.map_some, Option.getD_some]
    by_cases hjk : j.val = k.val
    · by_cases hr0 : r.val = 0
      · simp [hjk, hr0]
      · simp [hjk, show r.val = 1 by omega, Nat.add_comm]
    · simp [hjk, show 2 * k.val ≠ r.val + 2 * j.val by omega,
        show 2 * k.val + 1 ≠ r.val + 2 * j.val by omega]
  let P : PrimalRegularCode :=
    { toRegularCode := reg, secretLen := fun n => n + 1, genCol := gcol
      parityCheck_mul_gen := fun n => by
        ext i k
        simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [hH, hA]
        change ∑ _ : Fin 2, _ = 0
        simp only [Fin.sum_univ_two]
        split_ifs <;> decide
      surjective_parityCheck := fun n y => by
        refine ⟨fun idx =>
          if (finProdFinEquiv.symm idx).2.val = 0 then y (finProdFinEquiv.symm idx).1 else 0,
          funext fun i => ?_⟩
        simp only [Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [Equiv.symm_apply_apply, hH, ↓reduceIte, one_mul]
          change ∑ r : Fin 2, (if r.val = 0 then y i else 0) = y i
          simp
        · exact fun j _ hji => by simp [hH, show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
        · exact fun hi => (hi (Finset.mem_univ _)).elim }
  refine ⟨P, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, PolynomiallyBounded.const 2⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> realize_ppt [P, reg, gcol]

end Cslib.Crypto
