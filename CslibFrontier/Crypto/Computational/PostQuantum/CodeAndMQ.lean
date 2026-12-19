/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.PostQuantum.SyndromeDecoding
public import CslibFrontier.Crypto.Computational.PostQuantum.RankSyndromeDecoding
public import CslibFrontier.Crypto.Computational.PostQuantum.MQ
public import CslibFrontier.Crypto.Computational.PostQuantum.MinRank
public import CslibFrontier.Crypto.Primitives.HQC.Syndrome
public import CslibFrontier.Crypto.Protocols.MAYO.WhippedMap
public import CslibFrontier.Crypto.Protocols.McEliece
public import CslibFrontier.Crypto.Protocols.UOV.BlockKey
public import CslibFrontier.Crypto.Protocols.UOV.Games
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Code-Based and Multivariate Post-Quantum Spine

This module unifies the four canonical post-quantum search and decision problem spines:

1. `Cslib.Crypto.PostQuantum.SyndromeDecoding`: Hamming-metric Syndrome Decoding (SD);
2. `Cslib.Crypto.PostQuantum.RankSyndromeDecoding`: matrix-rank Rank Syndrome Decoding (RSD);
3. `Cslib.Crypto.PostQuantum.MQ`: Multivariate Quadratic (MQ) search and key-distinguishing;
4. `Cslib.Crypto.PostQuantum.MinRank`: homogeneous and inhomogeneous MinRank.

In addition to exposing the four problem spines, this module establishes exact algebraic and
game-level bridges across them and to the existing `McEliece`, `HQC`, `UOV`, and `MAYO` scheme
formalizations without duplicating or modifying any scheme module:

* **SD → RSD (diagonal-witness embedding):** `rsdOfSDInstance` maps every `SDInstance F r n` to
  an `n × n` `RSDInstance F r n n` placing each parity-check row on the diagonal. Because
  `rsdOfSDInstance` imposes no off-diagonal zero constraints, non-diagonal low-rank matrices can
  solve `rsdOfSDInstance inst` even when `inst` has no SD solution (for example, `H = I_2`,
  `s = ![1, 1]`, `w = 1` over `ZMod 2` has no weight-`≤ 1` SD solution, whereas the rank-`1`
  matrix `!![1, 1; 1, 1]` solves `rsdOfSDInstance inst`). Among diagonal witnesses
  `Matrix.diagonal e`, Mathlib's `Matrix.rank_diagonal` matches `hammingNorm e`, yielding the
  diagonal-witness equivalences `isSolution_rsdOfSDInstance_diagonal_iff` and
  `isExactSolution_rsdOfSDInstance_diagonal_iff`.
* **McEliece / Niederreiter → SD:** `sdOfMcElieceMasked` bridges masked Niederreiter public keys
  from `Cslib.Crypto.Protocols.McEliece` into `SDInstance F r n` over any commutative ring `F`,
  preserving syndromes, weights, and bounded-distance syndrome decoders.
* **HQC → systematic SD:** `hqcSystematicMatrix` builds `[I_n | circulant h]` over `ZMod 2` and
  proves exact algebraic equivalence `Cslib.Code.syndrome (hqcSystematicMatrix h) (x, y) =
  toZModSpace (Fin n) (HQC.syndrome h x y)` together with exact Hamming weight additivity
  `hammingNorm (x, y) = weight x + weight y`, lifting every sample in `HQC.realSyndromeLaw`
  into a valid weight-`2w` binary `SDInstance`.
* **UOV & MAYO → MQ:** `mqOfUOVIdeal`, `mqOfUOVBlock`, and `mqOfMAYO` bridge UOV ideal/block keys
  and MAYO's `whippedMap` into `MQInstance`, producing explicit nonzero oil-vector witnesses that
  drive `mqOilVanishingDistinguisher` to exact advantage `1 - |F|^{-m} ≥ 1/2`.
* **MQ (oil subspace) → MinRank (stacked `c`-block polar-matrix bridge):** for any quadratic map
  `P : MultivariateQuadraticMap F (Fin n) (Fin m)` vanishing on an oil subspace `O` of dimension
  `o`, stacking `c` polar-evaluation blocks `stackedPolarEvalMatrix P vs : Matrix (Fin (c * m))
  (Fin n) F` yields a `(c * m) × n` matrix vanishing on `O` whenever every `vs a ∈ O`, forcing
  `(stackedPolarEvalMatrix P vs).rank ≤ n - o` (`rank_stackedPolarEvalMatrix_le_of_vanishesOn`).
  Fixing `c` affine pivots and `s` shift directions yields the inhomogeneous MinRank instance
  `minRankOfMQStackedPolar P pivots shifts t` of shape `(c * m) × n`, which is strictly
  non-degenerate whenever `n - o < min (c * m) n` (e.g., `c = 2` on all Round-3 UOV parameter sets
  with `v < 2 * o`, and MAYO with `k * (n - o) < c * m'`), and specializes cleanly to
  `UOV.IdealKeyMaterial`, `UOV.BlockKeyMaterial`, and `MAYO.whippedMap` in every characteristic.

## Main definitions

* `Cslib.Crypto.PostQuantum.rsdOfSDInstance`: diagonal-check `n × n` map from `SDInstance` to
  `RSDInstance` (solution equivalence holds for diagonal witnesses `Matrix.diagonal e`).
* `Cslib.Crypto.PostQuantum.sdOfMcElieceMasked`: masked Niederreiter-to-SD bridge over
  `Cslib.Crypto.Protocols.McEliece`.
* `Cslib.Crypto.PostQuantum.hqcSystematicMatrix`, `Cslib.Crypto.PostQuantum.sdOfHQC`: HQC
  systematic parity-check matrix `[I_n | circulant h]` over `ZMod 2` and SD bridge.
* `Cslib.Crypto.PostQuantum.mqOfUOVIdeal`, `Cslib.Crypto.PostQuantum.uovIdealOilVector`,
  `Cslib.Crypto.PostQuantum.mqOfUOVBlock`, `Cslib.Crypto.PostQuantum.uovBlockOilVector`: UOV-to-MQ
  bridges and explicit nonzero oil witnesses.
* `Cslib.Crypto.PostQuantum.mayoInputEquiv`, `Cslib.Crypto.PostQuantum.mayoWhippedMQ`,
  `Cslib.Crypto.PostQuantum.mqOfMAYO`, `Cslib.Crypto.PostQuantum.mayoOilVector`: MAYO-to-MQ bridge
  and explicit product-oil witness.
* `Cslib.Crypto.PostQuantum.polarEvalMatrix`, `Cslib.Crypto.PostQuantum.stackedPolarEvalMatrix`,
  `Cslib.Crypto.PostQuantum.minRankOfMQStackedPolar`: stacked `c`-block rectangular polar-form
  MinRank instance of an MQ map.

## Main results

* `rsdSyndrome_rsdOfSDInstance_diagonal`, `isSolution_rsdOfSDInstance_diagonal_iff`,
  `isExactSolution_rsdOfSDInstance_diagonal_iff`: diagonal-witness SD-to-RSD syndrome and solution
  equivalences (for diagonal matrices `Matrix.diagonal e`, without off-diagonal zero constraints).
* `hqcSystematicMatrix_mulVec_append`, `hammingNorm_append_toZModSpace`,
  `isExactSolution_sdOfHQC`, `exists_sdExactSolution_of_mem_support_realSyndromeLaw`: HQC-to-SD
  exact algebraic and weight bridge theorems.
* `advantage_mqOilVanishingDistinguisher_uovIdeal`,
  `advantage_mqOilVanishingDistinguisher_uovBlock`, `mayoWhippedMQ_vanishesOn`,
  `advantage_mqOilVanishingDistinguisher_mayo`: UOV and MAYO oil-vanishing MQ distinguishing
  witnesses.
* `stackedPolarEvalMatrix_mulVec`, `eval_minRankOfMQStackedPolar`,
  `rank_stackedPolarEvalMatrix_le_of_vanishesOn`, `isSolution_minRankOfMQStackedPolar_of_mem`,
  `isSolution_minRankOfMQStackedPolar_uovIdeal`, `isSolution_minRankOfMQStackedPolar_uovBlock`,
  `isSolution_minRankOfMQStackedPolar_mayo`: characteristic-independent non-degenerate structural
  bridges from oil-subspace MQ maps (including UOV and MAYO) to bounded-rank inhomogeneous MinRank.

## References

* E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg ([BerlekampMcElieceVanTilborg1978]).
* P. Gaborit and G. Zémor ([GaboritZemor2016]).
* J. Patarin ([Patarin1996]).
* J. F. Buss, G. S. Frandsen, and J. O. Shallit ([BussFrandsenShallit1999]).
* HQC v5.1 ([HQC2026]), UOV v3.0 ([UOV2026]), and MAYO Round 3
  ([BeullensCamposCeliHessKannwischer2026]).
-/

public section

namespace Cslib.Crypto.PostQuantum

open _root_.Matrix Cslib.Probability
open Cslib.Crypto.PostQuantum.SyndromeDecoding
open Cslib.Crypto.PostQuantum.RankSyndromeDecoding
open Cslib.Crypto.PostQuantum.MQ
open Cslib.Crypto.PostQuantum.MinRank
open scoped NNReal

/-! ### 1. SyndromeDecoding → RankSyndromeDecoding (diagonal-witness embedding) -/

/-- Map a Syndrome Decoding instance `inst : SDInstance F r n` to an `n × n` Rank Syndrome Decoding
instance `RSDInstance F r n n` placing each parity-check row on the diagonal. Because no
off-diagonal zero constraints are imposed, non-diagonal low-rank matrices can solve
`rsdOfSDInstance inst` even when `inst` has no SD solution; solution equivalence
(`isSolution_rsdOfSDInstance_diagonal_iff`) applies only when RSD witnesses are restricted to
diagonal matrices `Matrix.diagonal e`. -/
@[expose] def rsdOfSDInstance {F : Type*} [Zero F] {r n : ℕ} (inst : SDInstance F r n) :
    RSDInstance F r n n where
  checkMaps i := Matrix.diagonal (inst.parityCheck i)
  syndrome := inst.syndrome
  rankBound := inst.weight

/-- The diagonal check map preserves the rank-bound feasibility invariant `rankBound ≤ min n n`. -/
theorem rsdOfSDInstance_rankBound_le_min {F : Type*} [Zero F] {r n : ℕ}
    {inst : SDInstance F r n} (hw : inst.weight ≤ n) :
    (rsdOfSDInstance inst).rankBound ≤ min n n := by
  simpa [rsdOfSDInstance] using hw

/-- The diagonal RSD syndrome of `rsdOfSDInstance inst` at `Matrix.diagonal e` equals the SD
syndrome `Cslib.Code.syndrome inst.parityCheck e`. -/
@[simp]
theorem rsdSyndrome_rsdOfSDInstance_diagonal {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) :
    rsdSyndrome (rsdOfSDInstance inst).checkMaps (Matrix.diagonal e) =
      Cslib.Code.syndrome inst.parityCheck e := by
  ext i
  simp only [rsdOfSDInstance, rsdSyndrome_apply, Cslib.Code.syndrome_eq, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Equivalence between bounded-weight SD solutions `e` of `inst` and diagonal RSD solutions
`Matrix.diagonal e` of `rsdOfSDInstance inst` (restricted to diagonal witnesses, not arbitrary
`n × n` matrices). -/
theorem isSolution_rsdOfSDInstance_diagonal_iff {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) :
    (rsdOfSDInstance inst).IsSolution (Matrix.diagonal e) ↔ inst.IsSolution e := by
  rw [RSDInstance.IsSolution, SDInstance.IsSolution, Matrix.rank_diagonal, Fintype.card_subtype,
    rsdSyndrome_rsdOfSDInstance_diagonal]
  rfl

/-- Equivalence between exact-weight SD solutions `e` of `inst` and diagonal exact-rank RSD
solutions `Matrix.diagonal e` of `rsdOfSDInstance inst` (restricted to diagonal witnesses, not
arbitrary `n × n` matrices). -/
theorem isExactSolution_rsdOfSDInstance_diagonal_iff {F : Type*} [Field F] [DecidableEq F]
    {r n : ℕ} (inst : SDInstance F r n) (e : Fin n → F) :
    (rsdOfSDInstance inst).IsExactSolution (Matrix.diagonal e) ↔ inst.IsExactSolution e := by
  rw [RSDInstance.IsExactSolution, SDInstance.IsExactSolution, Matrix.rank_diagonal,
    Fintype.card_subtype, rsdSyndrome_rsdOfSDInstance_diagonal]
  rfl

/-- Concrete non-degenerate witness for the diagonal SD → RSD bridge over `ZMod 2` (`r = 1`,
`n = 3`, `weight = 1`): `e₁ = ![1, 0, 0]` solves `rsdOfSDInstance inst`, whereas `e₃ = ![1, 1, 1]`
matches the syndrome `![1]` yet fails because `(Matrix.diagonal e₃).rank = 3 > 1`. -/
private example :
    let inst : SDInstance (ZMod 2) 1 3 := ⟨!![1, 1, 1], ![1], 1⟩
    let e₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
    let e₃ : Fin 3 → ZMod 2 := ![1, 1, 1]
    (rsdOfSDInstance inst).IsSolution (Matrix.diagonal e₁) ∧
      Cslib.Code.syndrome inst.parityCheck e₃ = inst.syndrome ∧
      ¬ (rsdOfSDInstance inst).IsSolution (Matrix.diagonal e₃) := by
  dsimp only
  refine ⟨(isSolution_rsdOfSDInstance_diagonal_iff _ _).mpr ⟨by decide, by
      ext i; fin_cases i
      simp [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩,
    by ext i; fin_cases i; rw [Cslib.Code.syndrome_eq]; decide,
    ?_⟩
  rw [isSolution_rsdOfSDInstance_diagonal_iff]
  rintro ⟨hw, _⟩
  exact absurd hw (by decide)

/-! ### 2. McEliece / Niederreiter → SyndromeDecoding bridge -/

section McElieceBridge

open Cslib.Crypto.Protocols.McEliece

/-- View a masked Niederreiter public key `niederreiterPubKey M H P` and ciphertext syndrome `s`
as an `SDInstance F r n` with error radius `t`. -/
@[expose] def sdOfMcElieceMasked {F : Type*} [CommRing F] {r n : ℕ}
    (M : Matrix (Fin r) (Fin r) F) (H : Matrix (Fin r) (Fin n) F) (P : Equiv.Perm (Fin n))
    (s : Fin r → F) (t : ℕ) : SDInstance F r n where
  parityCheck := niederreiterPubKey M H P
  syndrome := s
  weight := t

/-- For any unit-determinant scrambler `M`, permutation `P`, and bounded syndrome decoder
`synDecode` for `H`, Niederreiter decryption recovers every weight-`≤ t` witness of the masked
`SDInstance`. -/
theorem niederreiterDecrypt_solves_sdOfMcElieceMasked {F : Type*} [CommRing F] [DecidableEq F]
    {r n : ℕ} {M : Matrix (Fin r) (Fin r) F} {H : Matrix (Fin r) (Fin n) F}
    (hM : IsUnit M.det) (P : Equiv.Perm (Fin n)) {t : ℕ}
    {synDecode : (Fin r → F) → Option (Fin n → F)} (hsyn : IsSyndromeDecoder H t synDecode)
    {e : Fin n → F} (he : hammingNorm e ≤ t) :
    let H' := niederreiterPubKey M H P
    let inst := sdOfMcElieceMasked M H P (Cslib.Code.syndrome H' e) t
    inst.IsSolution e ∧ niederreiterDecrypt M P synDecode inst.syndrome = some e :=
  ⟨⟨he, rfl⟩, niederreiterDecrypt_isSyndromeDecoder hM hsyn e he⟩

/-- Evaluating the masked Niederreiter `SDInstance` parity-check matrix on any McEliece ciphertext
`mcElieceEncrypt (mcEliecePubKey S G P) m e` (for orthogonal `G * Hᵀ = 0`) yields the exact
Niederreiter error syndrome. -/
theorem sd_syndrome_matches_mcElieceEncrypt {F : Type*} [CommRing F] {k r n : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (M : Matrix (Fin r) (Fin r) F)
    {G : Matrix (Fin k) (Fin n) F} {H : Matrix (Fin r) (Fin n) F}
    (P : Equiv.Perm (Fin n)) (horth : G * Hᵀ = 0)
    (m : Fin k → F) (e : Fin n → F) (s : Fin r → F) (t : ℕ) :
    (sdOfMcElieceMasked M H P s t).evalSyndrome
      (mcElieceEncrypt (mcEliecePubKey S G P) m e) =
      Cslib.Code.syndrome (niederreiterPubKey M H P) e :=
  syndrome_mcElieceEncrypt (mcEliecePubKey_mul_niederreiterPubKey_transpose S M G H P horth) m e

end McElieceBridge

/-! ### 3. HQC → systematic binary SyndromeDecoding bridge -/

section HQCBridge

open Cslib.BitString Cslib.Crypto.HQC

/-- The systematic `[I_n | circulant h]` parity-check matrix over `ZMod 2` associated with an HQC
public circulant generator `h : BitString n`. -/
@[expose] def hqcSystematicMatrix {n : ℕ} (h : BitString n) :
    Matrix (Fin n) (Fin (n + n)) (ZMod 2) :=
  Matrix.of fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl k => if i = k then 1 else 0
    | Sum.inr k => bitEquiv.symm (Matrix.circulant h i k)

/-- Build the systematic binary `SDInstance (ZMod 2) n (n + n)` from an HQC public circulant `h`,
syndrome `s`, and combined error weight bound `w`. -/
@[expose] def sdOfHQC {n : ℕ} (h : BitString n) (s : BitString n) (w : ℕ) :
    SDInstance (ZMod 2) n (n + n) where
  parityCheck := hqcSystematicMatrix h
  syndrome := toZModSpace (Fin n) s
  weight := w

/-- Exact algebraic equivalence between `Cslib.Crypto.HQC.syndrome h x y` (`x + circulant h *ᵥ y`)
and systematic binary syndrome multiplication `[I_n | circulant h] *ᵥ (x, y)` over `ZMod 2`. -/
theorem hqcSystematicMatrix_mulVec_append {n : ℕ} (h x y : BitString n) :
    Cslib.Code.syndrome (hqcSystematicMatrix h)
      (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) =
      toZModSpace (Fin n) (HQC.syndrome h x y) := by
  ext i
  rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type]
  have hleft : ∑ k : Fin n,
      hqcSystematicMatrix h i (finSumFinEquiv (Sum.inl k)) *
        Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)
          (finSumFinEquiv (Sum.inl k)) =
      toZModSpace (Fin n) x i := by
    simp only [hqcSystematicMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [finSumFinEquiv_apply_left, Fin.append_left]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hright : ∑ k : Fin n,
      hqcSystematicMatrix h i (finSumFinEquiv (Sum.inr k)) *
        Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)
          (finSumFinEquiv (Sum.inr k)) =
      bitEquiv.symm ((Matrix.circulant h *ᵥ y) i) := by
    simp only [hqcSystematicMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [finSumFinEquiv_apply_right, Fin.append_right, toZModSpace_apply, Matrix.mulVec,
      dotProduct, map_sum, map_mul]
  rw [hleft, hright, HQC.syndrome, toZModSpace_apply, toZModSpace_apply, Pi.add_apply, map_add]

/-- Converting a `BitString n` to `Fin n → ZMod 2` via `toZModSpace` preserves Hamming weight. -/
@[simp, scoped grind =]
theorem hammingNorm_toZModSpace_eq_weight {n : ℕ} (x : BitString n) :
    hammingNorm (toZModSpace (Fin n) x) = BitString.weight x := by
  simp only [hammingNorm, BitString.weight, toZModSpace_apply]
  congr 1
  ext i
  cases hx : x i <;> simp [hx]

/-- Exact Hamming weight decomposition of the concatenated HQC secret `(x, y)` over `ZMod 2`:
`hammingNorm (append x y) = weight x + weight y`. -/
@[scoped grind =]
theorem hammingNorm_append_toZModSpace {n : ℕ} (x y : BitString n) :
    hammingNorm (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) =
      BitString.weight x + BitString.weight y := by
  rw [hammingNorm_append, hammingNorm_toZModSpace_eq_weight,
    hammingNorm_toZModSpace_eq_weight]

/-- Any pair `(x, y)` of Hamming weights `w` yields an exact weight-`(w + w)` SD solution for
`sdOfHQC h (HQC.syndrome h x y) (w + w)`. -/
theorem isExactSolution_sdOfHQC {n w : ℕ} (h x y : BitString n)
    (hx : BitString.weight x = w) (hy : BitString.weight y = w) :
    (sdOfHQC h (HQC.syndrome h x y) (w + w)).IsExactSolution
      (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) :=
  ⟨by rw [hammingNorm_append_toZModSpace, hx, hy]; rfl,
    hqcSystematicMatrix_mulVec_append h x y⟩

/-- Every sample in the support of `HQC.realSyndromeLaw n w hw b` yields a systematic binary
`SDInstance` admitting an exact weight-`(w + w)` solution. -/
theorem exists_sdExactSolution_of_mem_support_realSyndromeLaw {n w : ℕ} [NeZero n]
    (hw : w ≤ n) (b : Bool) {sample : HQC.SyndromeSample n}
    (hs : sample ∈ (HQC.realSyndromeLaw n w hw b).support) :
    ∃ e : Fin (n + n) → ZMod 2,
      (sdOfHQC sample.publicBlock sample.value (w + w)).IsExactSolution e := by
  supp_cases hs [HQC.realSyndromeLaw] with ⟨h, _, x, hx, y, hy, rfl⟩
  have hwx : BitString.weight x = w :=
    mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ x).mp hx)
  have hwy : BitString.weight y = w :=
    mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ y).mp hy)
  exact ⟨Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y),
    isExactSolution_sdOfHQC h x y hwx hwy⟩

end HQCBridge

/-! ### 4. UOV and MAYO → MQ bridges and oil-vanishing witnesses -/

section UOVAndMAYOToMQ

open Cslib.Crypto.UOV Cslib.Crypto.MAYO

/-- Package a UOV `IdealKeyMaterial` public map and target as an `MQInstance F (v + o) o`. -/
@[expose] def mqOfUOVIdeal {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (target : Fin o → F) : MQInstance F (v + o) o where
  map := key.publicMap
  target := target

/-- Explicit nonzero oil vector `key.inputEquiv⁻¹ (e_v)` in the hidden oil subspace of a UOV
`IdealKeyMaterial` when `0 < o`. -/
@[expose] def uovIdealOilVector {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) : Fin (v + o) → F :=
  key.inputEquiv.symm (Pi.single ⟨v, by omega⟩ 1)

/-- `uovIdealOilVector key ho` is nonzero. -/
theorem uovIdealOilVector_ne_zero {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    uovIdealOilVector key ho ≠ 0 := by
  intro h0
  have h1 := congrArg key.inputEquiv h0
  simp [uovIdealOilVector] at h1

/-- `uovIdealOilVector key ho` lies in the hidden oil subspace
`(oilSubspace F v o).comap key.inputEquiv.toLinearMap`. -/
theorem uovIdealOilVector_mem {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    uovIdealOilVector key ho ∈ (oilSubspace F v o).comap key.inputEquiv.toLinearMap := by
  intro i hi
  change key.inputEquiv (key.inputEquiv.symm (Pi.single ⟨v, by omega⟩ (1 : F))) i = 0
  rw [LinearEquiv.apply_symm_apply]
  have hne : i ≠ ⟨v, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp [hne]

/-- `key.publicMap` vanishes at `uovIdealOilVector key ho`. -/
theorem uovIdeal_publicMap_apply_oilVector_eq_zero {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    (mqOfUOVIdeal key 0).map (uovIdealOilVector key ho) = 0 :=
  key.publicMap_vanishesOn (uovIdealOilVector key ho) (uovIdealOilVector_mem key ho)

/-- **UOV-to-MQ oil-vanishing witness:** knowing `uovIdealOilVector key ho` separates
`pure key.publicMap` from `sampleUniformMQ F (v + o) o` with exact advantage `1 - |F|^{-o}`
(`≥ 1 / 2` for `2 ≤ |F|`). -/
theorem advantage_mqOilVanishingDistinguisher_uovIdeal {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {v o : ℕ} (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    Game.advantage
      (mqDistinguishRealGame (pure key.publicMap)
        (mqOilVanishingDistinguisher (uovIdealOilVector key ho)))
      (mqDistinguishUniformGame F (v + o) o
        (mqOilVanishingDistinguisher (uovIdealOilVector key ho))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ o := by
  refine advantage_mqOilVanishingDistinguisher F (pure key.publicMap)
    (uovIdealOilVector_ne_zero key ho) fun P hP => ?_
  have hEq : P = key.publicMap := by simpa [ProbComp.eval_pure] using hP
  rw [hEq]
  exact uovIdeal_publicMap_apply_oilVector_eq_zero key ho

/-- Package a Round-3 UOV `BlockKeyMaterial` public map and target as an
`MQInstance F (v + m) m`. -/
@[expose] def mqOfUOVBlock {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (target : Fin m → F) : MQInstance F (v + m) m where
  map := key.publicMap
  target := target

/-- Explicit nonzero oil vector `oilEmbed key.oilMatrix e_0` in `blockOilSubspace key.oilMatrix`
when `0 < m`. -/
@[expose] def uovBlockOilVector {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) : Fin (v + m) → F :=
  oilEmbed key.oilMatrix (Pi.single ⟨0, hm⟩ 1)

/-- `uovBlockOilVector key hm` is nonzero over any nontrivial commutative ring. -/
theorem uovBlockOilVector_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    uovBlockOilVector key hm ≠ 0 := by
  intro h0
  have hinj := oilEmbed_injective key.oilMatrix (h0.trans (map_zero (oilEmbed key.oilMatrix)).symm)
  exact one_ne_zero (α := F) (by simpa using congrFun hinj ⟨0, hm⟩)

/-- `key.publicMap` vanishes at `uovBlockOilVector key hm`. -/
theorem uovBlock_publicMap_apply_oilVector_eq_zero {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    (mqOfUOVBlock key 0).map (uovBlockOilVector key hm) = 0 :=
  key.publicMap_vanishesOn (uovBlockOilVector key hm)
    (oilEmbed_mem_blockOilSubspace key.oilMatrix _)

/-- **Round-3 UOV block-key oil-vanishing witness:** knowing `uovBlockOilVector key hm` separates
`pure key.publicMap` from `sampleUniformMQ F (v + m) m` with exact advantage `1 - |F|^{-m}`. -/
theorem advantage_mqOilVanishingDistinguisher_uovBlock {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {v m : ℕ} (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    Game.advantage
      (mqDistinguishRealGame (pure key.publicMap)
        (mqOilVanishingDistinguisher (uovBlockOilVector key hm)))
      (mqDistinguishUniformGame F (v + m) m
        (mqOilVanishingDistinguisher (uovBlockOilVector key hm))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ m := by
  refine advantage_mqOilVanishingDistinguisher F (pure key.publicMap)
    (uovBlockOilVector_ne_zero key hm) fun P hP => ?_
  have hEq : P = key.publicMap := by simpa [ProbComp.eval_pure] using hP
  rw [hEq]
  exact uovBlock_publicMap_apply_oilVector_eq_zero key hm

/-- Linear equivalence flattening MAYO's `k`-tuple input space `Fin k → Fin n → F` onto
`Fin (k * n) → F` via `finProdFinEquiv`. -/
@[expose] def mayoInputEquiv (F : Type*) [CommRing F] (k n : ℕ) :
    (Fin (k * n) → F) ≃ₗ[F] (Fin k → Fin n → F) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun y idx :=
    let p := finProdFinEquiv.symm idx
    y p.1 p.2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv y := funext fun i => funext fun j => by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- View MAYO's `whippedMap P E` directly as a `Cslib.MultivariateQuadraticMap F (Fin (k * n))
(Fin m')`. -/
@[expose] def mayoWhippedMQ {F : Type*} [CommRing F] {k n m m' : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F))) :
    Cslib.MultivariateQuadraticMap F (Fin (k * n)) (Fin m') :=
  (whippedMap P E).comp (mayoInputEquiv F k n).toLinearMap

/-- Package MAYO's flattened whipped quadratic map and target as an `MQInstance F (k * n) m'`. -/
@[expose] def mqOfMAYO {F : Type*} [CommRing F] {k n m m' : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    (target : Fin m' → F) : MQInstance F (k * n) m' where
  map := mayoWhippedMQ P E
  target := target

/-- Whenever `P` vanishes on an oil subspace `O`, MAYO's `mayoWhippedMQ P E` vanishes on the
flattened product oil subspace `(oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap`. -/
theorem mayoWhippedMQ_vanishesOn {F : Type*} [CommRing F] {k n m m' : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) :
    Cslib.MultivariateQuadraticMap.VanishesOn (mayoWhippedMQ P E)
      ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) :=
  (vanishesOn_whippedMap (E := E) hP).comp_comap (mayoInputEquiv F k n).toLinearMap

/-- Diagonal product-oil vector repeating `oVec` across all `k` MAYO input blocks. -/
@[expose] def mayoOilVector (F : Type*) [CommRing F] (k n : ℕ) (oVec : Fin n → F) :
    Fin (k * n) → F :=
  (mayoInputEquiv F k n).symm (fun _ => oVec)

/-- `mayoOilVector F k n oVec` is nonzero whenever `0 < k` and `oVec ≠ 0`. -/
theorem mayoOilVector_ne_zero {F : Type*} [CommRing F] {k n : ℕ} (hk : 0 < k)
    {oVec : Fin n → F} (ho : oVec ≠ 0) :
    mayoOilVector F k n oVec ≠ 0 := by
  intro h0
  have h1 : (fun _ : Fin k => oVec) = 0 := by
    have := congrArg (mayoInputEquiv F k n) h0
    simpa [mayoOilVector] using this
  exact ho (congrFun h1 ⟨0, hk⟩)

/-- `mayoOilVector F k n oVec` lies in the flattened product oil subspace whenever `oVec ∈ O`. -/
theorem mayoOilVector_mem {F : Type*} [CommRing F] {k n : ℕ} {O : Submodule F (Fin n → F)}
    {oVec : Fin n → F} (ho : oVec ∈ O) :
    mayoOilVector F k n oVec ∈
      (oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap := by
  change mayoInputEquiv F k n ((mayoInputEquiv F k n).symm fun _ => oVec) ∈ oilProductSpace O k
  rw [LinearEquiv.apply_symm_apply, mem_oilProductSpace]
  exact fun _ => ho

/-- **MAYO-to-MQ product-oil witness:** for any `oVec ∈ O` (`oVec ≠ 0`, `0 < k`),
`mayoOilVector F k n oVec` separates `pure (mayoWhippedMQ P E)` from `sampleUniformMQ F (k * n) m'`
with exact advantage `1 - |F|^{-m'}`. -/
theorem advantage_mqOilVanishingDistinguisher_mayo {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k n m m' : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O)
    (hk : 0 < k) {oVec : Fin n → F} (ho_mem : oVec ∈ O) (ho_ne : oVec ≠ 0) :
    Game.advantage
      (mqDistinguishRealGame (pure (mayoWhippedMQ P E))
        (mqOilVanishingDistinguisher (mayoOilVector F k n oVec)))
      (mqDistinguishUniformGame F (k * n) m'
        (mqOilVanishingDistinguisher (mayoOilVector F k n oVec))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ m' := by
  refine advantage_mqOilVanishingDistinguisher F (pure (mayoWhippedMQ P E))
    (mayoOilVector_ne_zero hk ho_ne) fun Q hQ => ?_
  have hEq : Q = mayoWhippedMQ P E := by simpa [ProbComp.eval_pure] using hQ
  rw [hEq]
  exact mayoWhippedMQ_vanishesOn E hP _ (mayoOilVector_mem ho_mem)

end UOVAndMAYOToMQ

/-! ### 5. Stacked Polar-Matrix MQ → MinRank Structural Bridge (UOV and MAYO) -/

section PolarMinRankBridge

open Cslib.Crypto.UOV Cslib.Crypto.MAYO

/-- Rectangular `m × n` polar-evaluation matrix `P'(·, v)` of a multivariate quadratic map
`P : F^n → F^m` at vector `v : Fin n → F`: entry `(k, j)` is `P.polarBilin (e_j) v k`. -/
@[expose] def polarEvalMatrix {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (v : Fin n → F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun k j => P.polarBilin (Pi.single j 1) v k

/-- Matrix-vector multiplication by `polarEvalMatrix P v` evaluates the bilinear polar form
`P.polarBilin x v` (valid in every characteristic). -/
@[simp, scoped grind =]
theorem polarEvalMatrix_mulVec {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (v x : Fin n → F) :
    polarEvalMatrix P v *ᵥ x = P.polarBilin x v := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by
    simpa using (Pi.basisFun F (Fin n)).sum_equivFun x |>.symm
  ext k
  conv_rhs => rw [hx, map_sum]
  simp only [polarEvalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, LinearMap.sum_apply,
    Finset.sum_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Stacked `(c * m) × n` rectangular polar-evaluation matrix `[P'(·, vs 0); …; P'(·, vs (c-1))]`
obtained by stacking `c` polar-evaluation blocks vertically. Stacking `c` oil vectors with
`n - o < min (c * m) n` produces a strictly non-degenerate low-rank matrix (e.g., `c = 2` covers
all standard UOV regimes `v < 2 * o`). -/
@[expose] def stackedPolarEvalMatrix {F : Type*} [CommRing F] {n m c : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (vs : Fin c → Fin n → F) :
    Matrix (Fin (c * m)) (Fin n) F :=
  Matrix.of fun row j =>
    let p := finProdFinEquiv.symm row
    polarEvalMatrix P (vs p.1) p.2 j

/-- Evaluating `stackedPolarEvalMatrix P vs *ᵥ x` at block row `(a, k)` yields
`P.polarBilin x (vs a) k` (valid in every characteristic). -/
@[simp]
theorem stackedPolarEvalMatrix_mulVec {F : Type*} [CommRing F] {n m c : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (vs : Fin c → Fin n → F)
    (x : Fin n → F) (a : Fin c) (k : Fin m) :
    (stackedPolarEvalMatrix P vs *ᵥ x) (finProdFinEquiv (a, k)) = P.polarBilin x (vs a) k := by
  rw [← polarEvalMatrix_mulVec P (vs a) x]
  simp only [stackedPolarEvalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Equiv.symm_apply_apply]

/-- `stackedPolarEvalMatrix P` is additive in the stacked vector tuple `vs`. -/
theorem stackedPolarEvalMatrix_add {F : Type*} [CommRing F] {n m c : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (vs₁ vs₂ : Fin c → Fin n → F) :
    stackedPolarEvalMatrix P (vs₁ + vs₂) =
      stackedPolarEvalMatrix P vs₁ + stackedPolarEvalMatrix P vs₂ := by
  ext row j
  simp [stackedPolarEvalMatrix, polarEvalMatrix, map_add]

/-- `stackedPolarEvalMatrix P` is homogeneous in the stacked vector tuple `vs`. -/
theorem stackedPolarEvalMatrix_smul {F : Type*} [CommRing F] {n m c : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (r : F) (vs : Fin c → Fin n → F) :
    stackedPolarEvalMatrix P (r • vs) = r • stackedPolarEvalMatrix P vs := by
  ext row j
  simp [stackedPolarEvalMatrix, polarEvalMatrix, map_smul]

/-- `stackedPolarEvalMatrix P` preserves finite sums in the stacked vector tuple `vs`. -/
theorem stackedPolarEvalMatrix_sum {F : Type*} [CommRing F] {ι : Type*} {n m c : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (s : Finset ι)
    (f : ι → Fin c → Fin n → F) :
    stackedPolarEvalMatrix P (∑ i ∈ s, f i) = ∑ i ∈ s, stackedPolarEvalMatrix P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext row j
    simp [stackedPolarEvalMatrix, polarEvalMatrix]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stackedPolarEvalMatrix_add, ih, Finset.sum_insert ha]

/-- Inhomogeneous `(c * m) × n` stacked polar-matrix MinRank instance parameterized by `c` fixed
affine pivot vectors `pivots : Fin c → Fin n → F` and `s` shift directions
`shifts : Fin s → Fin n → F`, with rank bound `t`. Choosing `pivots` outside `span shifts` prevents
any single-block zeroing degeneracy. -/
@[expose] def minRankOfMQStackedPolar {F : Type*} [CommRing F] {n m c s : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (pivots : Fin c → Fin n → F) (shifts : Fin s → Fin n → F) (t : ℕ) :
    MinRankInstance F (c * s) (c * m) n where
  matrices idx :=
    let p := finProdFinEquiv.symm idx
    stackedPolarEvalMatrix P (Pi.single p.1 (shifts p.2))
  target := stackedPolarEvalMatrix P pivots
  rankBound := t

/-- Evaluating `minRankOfMQStackedPolar P pivots shifts t` at flattened coefficients `w` yields
`stackedPolarEvalMatrix P (fun a => pivots a + ∑ j, W a j • shifts j)` where
`W = mayoInputEquiv F c s w`. -/
@[simp]
theorem eval_minRankOfMQStackedPolar {F : Type*} [CommRing F] {n m c s : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (pivots : Fin c → Fin n → F) (shifts : Fin s → Fin n → F) (t : ℕ) (w : Fin (c * s) → F) :
    (minRankOfMQStackedPolar P pivots shifts t).eval w =
      stackedPolarEvalMatrix P
        (fun a => pivots a + ∑ j : Fin s, mayoInputEquiv F c s w a j • shifts j) := by
  have hcomb : linearComb (minRankOfMQStackedPolar P pivots shifts t).matrices w =
      stackedPolarEvalMatrix P (fun a => ∑ j : Fin s, mayoInputEquiv F c s w a j • shifts j) := by
    rw [linearComb, ← finProdFinEquiv.sum_comp]
    have hterm : ∀ p : Fin c × Fin s,
        w (finProdFinEquiv p) •
            (minRankOfMQStackedPolar P pivots shifts t).matrices (finProdFinEquiv p) =
          stackedPolarEvalMatrix P (mayoInputEquiv F c s w p.1 p.2 • Pi.single p.1 (shifts p.2)) :=
      fun p => by
        simp only [minRankOfMQStackedPolar, Equiv.symm_apply_apply, stackedPolarEvalMatrix_smul]
        rfl
    simp_rw [hterm]
    rw [← stackedPolarEvalMatrix_sum, Fintype.sum_prod_type]
    congr 1
    ext a i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [MinRankInstance.eval, hcomb, minRankOfMQStackedPolar, ← stackedPolarEvalMatrix_add]
  rfl

/-- Whenever `P` vanishes on an oil subspace `O` and every `vs a ∈ O`, the entire subspace `O`
lies in the kernel of `(stackedPolarEvalMatrix P vs).mulVecLin`. -/
theorem le_ker_stackedPolarEvalMatrix_of_vanishesOn {F : Type*} [CommRing F] {n m c : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) {vs : Fin c → Fin n → F}
    (hvs : ∀ a, vs a ∈ O) :
    O ≤ LinearMap.ker (stackedPolarEvalMatrix P vs).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext row
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective row
  rw [stackedPolarEvalMatrix_mulVec, hP.polarBilin_eq_zero hx (hvs a)]
  rfl

/-- **Stacked polar-matrix rank bound (any characteristic):** whenever `P : F^n → F^m` vanishes on
an oil subspace `O` and every `vs a ∈ O`, `stackedPolarEvalMatrix P vs` has rank at most
`n - Module.finrank F O`, regardless of the stacking count `c`. -/
theorem rank_stackedPolarEvalMatrix_le_of_vanishesOn {F : Type*} [Field F] {n m c : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) {vs : Fin c → Fin n → F}
    (hvs : ∀ a, vs a ∈ O) :
    (stackedPolarEvalMatrix P vs).rank ≤ n - Module.finrank F O := by
  have hle : Module.finrank F O ≤
      Module.finrank F (LinearMap.ker (stackedPolarEvalMatrix P vs).mulVecLin) :=
    Submodule.finrank_mono (le_ker_stackedPolarEvalMatrix_of_vanishesOn hP hvs)
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackedPolarEvalMatrix P vs).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

/-- **Structural MQ-to-MinRank bridge (stacked polar matrices):** any nonzero coefficient matrix
`W : Fin c → Fin s → F` whose affine rows `pivots a + ∑ j, W a j • shifts j` all lie in the oil
subspace `O` yields a solution `(mayoInputEquiv F c s).symm W` of the `(c * m) × n` inhomogeneous
MinRank instance `minRankOfMQStackedPolar P pivots shifts (n - Module.finrank F O)`. -/
theorem isSolution_minRankOfMQStackedPolar_of_mem {F : Type*} [Field F] {n m c s : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O)
    (pivots : Fin c → Fin n → F) (shifts : Fin s → Fin n → F)
    {W : Fin c → Fin s → F} (hW_ne : W ≠ 0)
    (hW_mem : ∀ a, pivots a + ∑ j : Fin s, W a j • shifts j ∈ O) :
    (minRankOfMQStackedPolar P pivots shifts (n - Module.finrank F O)).IsSolution
      ((mayoInputEquiv F c s).symm W) := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply hW_ne
    have h1 := congrArg (mayoInputEquiv F c s) h0
    simpa using h1
  · rw [eval_minRankOfMQStackedPolar]
    simpa only [minRankOfMQStackedPolar, LinearEquiv.apply_symm_apply] using
      rank_stackedPolarEvalMatrix_le_of_vanishesOn hP hW_mem

/-- The coordinate oil subspace `UOV.oilSubspace F v o` has exact dimension `o`. -/
theorem finrank_uovOilSubspace (F : Type) [Field F] (v o : ℕ) :
    Module.finrank F (oilSubspace F v o) = o := by
  let e : oilSubspace F v o ≃ₗ[F] (Fin o → F) :=
    { toFun := fun x j => x.val ⟨v + j.val, by omega⟩
      invFun := fun y =>
        ⟨fun i => if h : i.val < v then 0 else y ⟨i.val - v, by omega⟩,
         fun i hi => by simp [hi]⟩
      left_inv := fun x => Subtype.ext <| funext fun i => by
        dsimp only
        split_ifs with h
        · exact (x.property i h).symm
        · exact congrArg x.val (Fin.ext (by dsimp; omega))
      right_inv := fun y => funext fun j => by
        dsimp only
        have hnot : ¬ (v + j.val < v) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg y (Fin.ext (by dsimp; omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The hidden oil subspace `(oilSubspace F v o).comap key.inputEquiv.toLinearMap` of a UOV
`IdealKeyMaterial` has exact dimension `o`. -/
theorem finrank_uovIdealOilSubspace {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) :
    Module.finrank F ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) = o := by
  let e : ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) ≃ₗ[F] oilSubspace F v o :=
    { toFun := fun x => ⟨key.inputEquiv x.val, x.property⟩
      invFun := fun y => ⟨key.inputEquiv.symm y.val, by
        change key.inputEquiv (key.inputEquiv.symm y.val) ∈ oilSubspace F v o
        simp [y.property]⟩
      left_inv := fun x => Subtype.ext (key.inputEquiv.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (key.inputEquiv.apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (map_add key.inputEquiv _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul key.inputEquiv c _) }
  rw [e.finrank_eq, finrank_uovOilSubspace]

/-- **UOV ideal-key → stacked-polar MinRank bridge:** any nonzero `W : Fin c → Fin s → F` whose
affine rows `pivots a + ∑ j, W a j • shifts j` lie in the hidden oil subspace solves the
`(c * o) × (v + o)` inhomogeneous MinRank instance `minRankOfMQStackedPolar key.publicMap pivots
shifts v` (strictly non-degenerate whenever `v < c * o`). -/
theorem isSolution_minRankOfMQStackedPolar_uovIdeal {F : Type} [Field F] {v o c s : ℕ}
    (key : IdealKeyMaterial F v o)
    (pivots : Fin c → Fin (v + o) → F) (shifts : Fin s → Fin (v + o) → F)
    {W : Fin c → Fin s → F} (hW_ne : W ≠ 0)
    (hW_mem : ∀ a, pivots a + ∑ j : Fin s, W a j • shifts j ∈
      (oilSubspace F v o).comap key.inputEquiv.toLinearMap) :
    (minRankOfMQStackedPolar key.publicMap pivots shifts v).IsSolution
      ((mayoInputEquiv F c s).symm W) := by
  have hdim : (v + o) - Module.finrank F ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) =
      v := by
    rw [finrank_uovIdealOilSubspace]
    omega
  have hsol := isSolution_minRankOfMQStackedPolar_of_mem key.publicMap_vanishesOn
    pivots shifts hW_ne hW_mem
  rw [hdim] at hsol
  exact hsol

/-- The Round-3 UOV block oil subspace `blockOilSubspace key.oilMatrix` has exact dimension `m`. -/
theorem finrank_uovBlockOilSubspace {F : Type*} [Field F] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) F) :
    Module.finrank F (blockOilSubspace O) = m := by
  have hsub : blockOilSubspace O = LinearMap.range (oilEmbed O) := by
    ext z
    simp [mem_blockOilSubspace]
  rw [hsub]
  let e : (Fin m → F) ≃ₗ[F] LinearMap.range (oilEmbed O) :=
    LinearEquiv.ofInjective (oilEmbed O) (oilEmbed_injective O)
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Canonical oil-coordinate pivots `e_{v + a}` for the systematic `c`-block Round-3 UOV
stacked-polar MinRank instance (`c ≤ m`). -/
@[expose] def uovBlockPivots (F : Type*) [Zero F] [One F] (v m c : ℕ) (hc : c ≤ m) :
    Fin c → Fin (v + m) → F :=
  fun a => Pi.single ⟨v + a.val, by omega⟩ 1

/-- Canonical vinegar-coordinate shift directions `e_i` for Round-3 UOV (`i : Fin v`). -/
@[expose] def uovBlockShifts (F : Type*) [Zero F] [One F] (v m : ℕ) :
    Fin v → Fin (v + m) → F :=
  fun i => Pi.single ⟨i.val, by omega⟩ 1

/-- **Round-3 UOV block-key → stacked-polar MinRank bridge:** for any `c ≤ m` where the first `c`
columns of `key.oilMatrix` are nonzero (`W a i := key.oilMatrix i ⟨a, _⟩`), the flattened oil
submatrix `(mayoInputEquiv F c v).symm W` solves the systematic `(c * m) × (v + m)` inhomogeneous
MinRank instance with rank bound `≤ v` (strictly `< min (c * m) (v + m)` whenever `v < c * m`,
covering all Round-3 UOV parameter sets at `c = 2`). -/
theorem isSolution_minRankOfMQStackedPolar_uovBlock {F : Type*} [Field F] {v m c : ℕ}
    (key : BlockKeyMaterial F v m) (hc : c ≤ m)
    (hO : (fun (a : Fin c) (i : Fin v) => key.oilMatrix i ⟨a.val, by omega⟩) ≠ 0) :
    (minRankOfMQStackedPolar key.publicMap
      (uovBlockPivots F v m c hc) (uovBlockShifts F v m) v).IsSolution
      ((mayoInputEquiv F c v).symm fun a i => key.oilMatrix i ⟨a.val, by omega⟩) := by
  have hdim : (v + m) - Module.finrank F (blockOilSubspace key.oilMatrix) = v := by
    rw [finrank_uovBlockOilSubspace]
    omega
  have hmem : ∀ a : Fin c,
      uovBlockPivots F v m c hc a +
        ∑ i : Fin v, key.oilMatrix i ⟨a.val, by omega⟩ • uovBlockShifts F v m i ∈
      blockOilSubspace key.oilMatrix := by
    intro a
    have heq : uovBlockPivots F v m c hc a +
        ∑ i : Fin v, key.oilMatrix i ⟨a.val, by omega⟩ • uovBlockShifts F v m i =
        oilEmbed key.oilMatrix (Pi.single ⟨a.val, by omega⟩ 1) := by
      ext k
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [uovBlockPivots, uovBlockShifts, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, finSumFinEquiv_apply_left, oilEmbed_apply, Fin.append_left, Matrix.mulVec,
          dotProduct]
        have hne_piv : (Fin.castAdd m i : Fin (v + m)) ≠ ⟨v + a.val, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [Pi.single_eq_of_ne hne_piv, zero_add]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single ⟨a.val, by omega⟩]
        · have hEq : (Fin.castAdd m i : Fin (v + m)) = ⟨i.val, by omega⟩ := Fin.ext rfl
          simp [hEq]
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro i' _ hi'
          have hne : (Fin.castAdd m i : Fin (v + m)) ≠ ⟨i'.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; exact fun h => hi' (Fin.ext h.symm))
          simp [Pi.single_eq_of_ne hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [uovBlockPivots, uovBlockShifts, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, finSumFinEquiv_apply_right, oilEmbed_apply, Fin.append_right]
        have hsum0 : ∑ i : Fin v,
            key.oilMatrix i ⟨a.val, by omega⟩ *
              (Pi.single ⟨i.val, by omega⟩ (1 : F) : Fin (v + m) → F) (Fin.natAdd v j) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne : (Fin.natAdd v j : Fin (v + m)) ≠ ⟨i.val, by omega⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            simp [Pi.single_eq_of_ne hne]
        rw [hsum0, add_zero]
        by_cases hj : j = ⟨a.val, by omega⟩
        · subst hj
          have hEq : (Fin.natAdd v ⟨a.val, by omega⟩ : Fin (v + m)) = ⟨v + a.val, by omega⟩ :=
            Fin.ext rfl
          simp [hEq]
        · have hne : (Fin.natAdd v j : Fin (v + m)) ≠ ⟨v + a.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; exact fun h => hj (Fin.ext (by dsimp; omega)))
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
    rw [heq]
    exact oilEmbed_mem_blockOilSubspace key.oilMatrix _
  have hsol := isSolution_minRankOfMQStackedPolar_of_mem key.publicMap_vanishesOn
    (uovBlockPivots F v m c hc) (uovBlockShifts F v m) hO hmem
  rw [hdim] at hsol
  exact hsol

/-- The flattened MAYO product oil subspace has exact dimension `k * Module.finrank F O`. -/
theorem finrank_mayoOilProductSpace {F : Type*} [Field F] {k n : ℕ}
    (O : Submodule F (Fin n → F)) :
    Module.finrank F ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) =
      k * Module.finrank F O := by
  let e1 : ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) ≃ₗ[F]
      oilProductSpace O k :=
    { toFun := fun x => ⟨mayoInputEquiv F k n x.val, x.property⟩
      invFun := fun y => ⟨(mayoInputEquiv F k n).symm y.val, by
        change mayoInputEquiv F k n ((mayoInputEquiv F k n).symm y.val) ∈ oilProductSpace O k
        simp [y.property]⟩
      left_inv := fun x => Subtype.ext ((mayoInputEquiv F k n).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((mayoInputEquiv F k n).apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (map_add (mayoInputEquiv F k n) _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul (mayoInputEquiv F k n) c _) }
  let e2 : oilProductSpace O k ≃ₗ[F] (Fin k → O) :=
    { toFun := fun y i => ⟨y.val i, (mem_oilProductSpace.mp y.property) i⟩
      invFun := fun z => ⟨fun i => (z i).val, mem_oilProductSpace.mpr fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [(e1.trans e2).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **MAYO whipped-map → stacked-polar MinRank bridge:** whenever `P` vanishes on an oil subspace
`O` and `W : Fin c → Fin s → F` is nonzero with every affine row
`pivots a + ∑ j, W a j • shifts j` lying in the flattened product oil subspace,
`(mayoInputEquiv F c s).symm W` solves the `(c * m') × (k * n)` inhomogeneous MinRank instance
`minRankOfMQStackedPolar (mayoWhippedMQ P E) pivots shifts (k * n - k * Module.finrank F O)`
(strictly non-degenerate whenever `k * (n - Module.finrank F O) < min (c * m') (k * n)`). -/
theorem isSolution_minRankOfMQStackedPolar_mayo {F : Type*} [Field F] {k n m m' c s : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O)
    (pivots : Fin c → Fin (k * n) → F) (shifts : Fin s → Fin (k * n) → F)
    {W : Fin c → Fin s → F} (hW_ne : W ≠ 0)
    (hW_mem : ∀ a, pivots a + ∑ j : Fin s, W a j • shifts j ∈
      (oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) :
    (minRankOfMQStackedPolar (mayoWhippedMQ P E) pivots shifts
        (k * n - k * Module.finrank F O)).IsSolution
      ((mayoInputEquiv F c s).symm W) := by
  rw [← finrank_mayoOilProductSpace (k := k) O]
  exact isSolution_minRankOfMQStackedPolar_of_mem (mayoWhippedMQ_vanishesOn E hP)
    pivots shifts hW_ne hW_mem

/-- **Checked non-degeneracy witness for the stacked-polar UOV → MinRank bridge** at `F = ZMod 2`,
`v = 3`, `m = 2`, `c = 2` (matrix shape `4 × 5`, target rank `t = 3 < min 4 5 = 4`): for an
explicit `BlockKeyMaterial (ZMod 2) 3 2` with nonzero oil matrix, the secret oil witness `wOil`
solves the `4 × 5` inhomogeneous MinRank instance (`rank ≤ 3`), whereas the nonzero wrong witness
`wWrong` fails because its stacked polar matrix has exact rank `4 > 3`. -/
private example :
    let key : BlockKeyMaterial (ZMod 2) 3 2 :=
      { oilMatrix := !![1, 0; 0, 0; 0, 0]
        vinegarBlock := ![0, 0]
        mixedBlock := ![!![1, 1; 0, 0; 0, 0], !![0, 0; 1, 0; 0, 1]]
        isUpperTriangular_vinegarBlock := fun i => by fin_cases i <;> exact fun _ _ _ => rfl }
    let inst := minRankOfMQStackedPolar key.publicMap
      (uovBlockPivots (ZMod 2) 3 2 2 le_rfl) (uovBlockShifts (ZMod 2) 3 2) 3
    let wOil : Fin (2 * 3) → ZMod 2 :=
      (mayoInputEquiv (ZMod 2) 2 3).symm fun a i => key.oilMatrix i a
    let wWrong : Fin (2 * 3) → ZMod 2 :=
      (mayoInputEquiv (ZMod 2) 2 3).symm fun a i => if a = 1 ∧ i = 1 then 1 else 0
    inst.IsSolution wOil ∧ wWrong ≠ 0 ∧ ¬ inst.IsSolution wWrong := by
  dsimp only
  set key : BlockKeyMaterial (ZMod 2) 3 2 :=
    { oilMatrix := !![1, 0; 0, 0; 0, 0]
      vinegarBlock := ![0, 0]
      mixedBlock := ![!![1, 1; 0, 0; 0, 0], !![0, 0; 1, 0; 0, 1]]
      isUpperTriangular_vinegarBlock := fun i => by fin_cases i <;> exact fun _ _ _ => rfl }
  set inst := minRankOfMQStackedPolar key.publicMap
    (uovBlockPivots (ZMod 2) 3 2 2 le_rfl) (uovBlockShifts (ZMod 2) 3 2) 3
  set wOil : Fin (2 * 3) → ZMod 2 :=
    (mayoInputEquiv (ZMod 2) 2 3).symm fun a i => key.oilMatrix i a
  set wWrong : Fin (2 * 3) → ZMod 2 :=
    (mayoInputEquiv (ZMod 2) 2 3).symm fun a i => if a = 1 ∧ i = 1 then 1 else 0
  have hO_ne : (fun (a : Fin 2) (i : Fin 3) => key.oilMatrix i a) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) 0
    simp [key] at h1
  have hOil : inst.IsSolution wOil :=
    isSolution_minRankOfMQStackedPolar_uovBlock key le_rfl hO_ne
  have hWrong_ne : wWrong ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrArg (mayoInputEquiv (ZMod 2) 2 3) h0) 1) 1
    simp [wWrong] at h1
  refine ⟨hOil, hWrong_ne, ?_⟩
  rintro ⟨_, hrank⟩
  have hmat : inst.eval wWrong =
      !![(1 : ZMod 2), 0, 0, 0, 1; 0, 1, 0, 0, 0; 1, 0, 0, 1, 0; 0, 0, 1, 1, 0] := by
    rw [show inst.eval wWrong = stackedPolarEvalMatrix key.publicMap
      (fun a => uovBlockPivots (ZMod 2) 3 2 2 le_rfl a +
        ∑ i : Fin 3, (if a = 1 ∧ i = 1 then (1 : ZMod 2) else 0) •
          uovBlockShifts (ZMod 2) 3 2 i) by
      simp only [inst, wWrong, eval_minRankOfMQStackedPolar, LinearEquiv.apply_symm_apply]]
    decide
  have hsurj : Function.Surjective (inst.eval wWrong).mulVecLin := by
    rw [hmat]
    intro y
    refine ⟨![0, y 1, y 3 + y 2, y 2, y 0], ?_⟩
    ext r
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc, CharTwo.add_self_eq_zero]
  have hrank4 : (inst.eval wWrong).rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hbound : inst.rankBound = 3 := rfl
  omega

end PolarMinRankBridge

end Cslib.Crypto.PostQuantum
