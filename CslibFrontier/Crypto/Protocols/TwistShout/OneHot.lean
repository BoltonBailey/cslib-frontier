/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# One-Hot Addressing, `d`-Dimensional Tensor Decomposition, and Batched One-Hot PIOPs

This module provides an original algebraic and interactive-proof foundation motivated by the
**Twist and Shout** memory-checking and lookup arguments of Setty, Thaler, and Zhu
([SettyThalerZhu2025], IACR ePrint 2025/105; ePrint PDF not inspected locally, not a
primary-source checked `register_result` claim — see
`https://github.com/cslib-community/cslib-frontier/issues/18396`).

It builds directly on `Cslib.BitString.multilinearExtension`, `Cslib.BitString.eqPoly`,
`Cslib.BitString.block`, `Cslib.BitString.blocksEquiv`, `Cslib.BitString.fstBits`,
`Cslib.BitString.sndBits`, `Cslib.Interactive.Sumcheck`, and
`Cslib.Probability.toOuterMeasure_uniform_linearComb_eq_zero`.

## Scope and model boundary

* Models chunk multilinear oracles abstractly via `chunkMleOracleInterface` rather than a
  cryptographic polynomial commitment scheme; PCS compilation is outside this layer.
* All multilinear extensions and sumcheck polynomials are `noncomputable` algebraic objects with
  no formalization of sublinear prover or verifier runtime.
* The batched one-hot check (`oneHotCheckCore`) relies on Booleanity plus Hamming-weight-1 and
  therefore requires `2 ^ c ≤ ringChar F` over finite fields (sharp at `2 ^ c = ringChar F + 1`,
  witnessed inline over `ZMod 2` and `ZMod 3`); small-characteristic one-hot PIOP variants,
  zero-knowledge blinding, and Fiat–Shamir compilation are out of scope.
* Tracking issue: `https://github.com/cslib-community/cslib-frontier/issues/18396`; primary ePrint
  PDF was gated by an anti-bot challenge and not inspected locally, so no `register_result` claim
  is made.

## Main definitions

* `ChunkIdx`, `AddrIdx`, `CycleIdx`, `ChunkTable`: hypercube index types and `m`-chunk indicator
  tables.
* `IsOneHot`, `extractOneHot`: one-hot vector predicate over a ring and deterministic active-index
  extraction.
* `tensorAddr`, `honestChunkTable`, `AllChunksBoolean`, `AllChunksHammingOne`, `AllChunksOneHot`,
  `extractTensorAddr`: `d`-dimensional tensor address decomposition, honesty, and extraction.
* `ChunkQuery`, `chunkMleOracleInterface`: multilinear polynomial evaluation oracle interface for
  a family of `m` chunk tables.
* `BoolBatchParam`, `boolBatchSpec`, `BoolCheckEnd`, `boolCheckSpec`, `boolCheckTarget`,
  `HammingBatchParam`, `hammingBatchSpec`, `HammingCheckEnd`, `hammingCheckSpec`,
  `hammingCheckTarget`, `oneHotCheckSpec`, `OneHotCheckEnd`, `oneHotCheckTarget`,
  `oneHotCheckCoreVerifier`, `oneHotCheckCore`, `oneHotCheckCoreRbrError`,
  `pairOneHotUnitStep`: polymorphic `m`-chunk batched one-hot checking core reduction (reused at
  `m = d` for Shout and `m = 2 * d` for Twist) and its zero-round statement-pairing adapter.

## Main results

* `isOneHot_piSingle`, `IsOneHot.unique_addr`, `IsOneHot.sum_mul`, `IsOneHot.sum_eq_one`,
  `IsOneHot.boolean`, `isOneHot_iff_boolean_and_sum_eq_one`, `extractOneHot_spec`:
  algebraic characterization and extraction of one-hot vectors over integral domains with
  `ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F`.
* `allChunksOneHot_honestChunkTable`, `tensorAddr_honestChunkTable`, `allChunksOneHot_iff`,
  `isOneHot_tensorAddr`, `tensorAddr_extractTensorAddr`, `sum_tensorAddr_mul`,
  `eval_mle_tensorAddr_at_cycle`, `eval_mle_tensorAddr_eq_sum_cycle`: tensor addressing soundness,
  fixed-cycle MLE factorization, and the Shout/Twist virtualization identity.
* `oneHotCheckCore_verifier_eq`, `sum_oneHotCheckCoreRbrError`, `oneHotCheckCore_complete`,
  `oneHotCheckCore_rbrSound`, `pairOneHotUnitStep_complete`, `pairOneHotUnitStep_rbrSound`:
  witness independence, perfect completeness, and round-by-round soundness of `oneHotCheckCore`
  (with total error `(5 * c + 5 * t + 2) / |F|` whenever `2 ^ c ≤ ringChar F`) and of its
  statement-pairing adapter.

## References

* S. Setty, J. Thaler, and M. Zhu, *Twist and Shout: Faster memory checking arguments via one-hot
  addressing and increments* ([SettyThalerZhu2025], IACR ePrint 2025/105).
-/

public section

namespace Cslib.Crypto.Protocols.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Hypercube Index Abbreviations and Block-MLE Helpers -/

section Coordinates

/-- A single chunk address index of `c` bits (`2^c` chunk addresses). -/
abbrev ChunkIdx (c : ℕ) : Type := Fin c → Bool

/-- A `d`-dimensional decomposed address index of `d` chunks of `c` bits (`2^(d*c)` addresses). -/
abbrev AddrIdx (d c : ℕ) : Type := Fin d → Fin c → Bool

/-- A cycle / timestamp index of `t` bits (`2^t` execution cycles). -/
abbrev CycleIdx (t : ℕ) : Type := Fin t → Bool

/-- A family of `m` chunk-indicator tables, each indexed by a `c`-bit chunk address and a `t`-bit
cycle. -/
abbrev ChunkTable (F : Type*) (m c t : ℕ) : Type _ := Fin m → ChunkIdx c → CycleIdx t → F

/-- `bitPoint` commutes with `blocksEquiv.symm` on `d`-chunk hypercube addresses. -/
theorem bitPoint_blocksEquiv_symm {R : Type*} [CommRing R] {d c : ℕ} (k : AddrIdx d c) :
    bitPoint (R := R) (blocksEquiv.symm k) =
      blocksEquiv.symm (fun i => bitPoint (R := R) (k i)) := by
  ext idx
  simp [bitPoint, blocksEquiv]

private lemma eval_eqPoly_blocksEquiv_symm {R : Type*} [CommRing R] {d c : ℕ}
    (u x : Fin d → Fin c → R) :
    eval (blocksEquiv.symm x) (eqPoly (blocksEquiv.symm u)) =
      ∏ i : Fin d, eval (x i) (eqPoly (u i)) := by
  simp only [eval_eqPoly]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
  simp only [blocksEquiv_symm_apply, Equiv.symm_apply_apply]

end Coordinates

/-! ### Section 2: One-Hot Vectors and Characteristic-Aware Characterization -/

section OneHotAlgebra

/-- Predicate that a vector `v : ι → F` is one-hot: equal to `1` at some index `a` and `0`
everywhere else. -/
@[expose] def IsOneHot {ι F : Type*} [Zero F] [One F] (v : ι → F) : Prop :=
  ∃ a : ι, v a = 1 ∧ ∀ k : ι, k ≠ a → v k = 0

/-- Every standard unit vector `Pi.single a (1 : F)` is one-hot. -/
theorem isOneHot_piSingle {ι F : Type*} [DecidableEq ι] [Zero F] [One F] (a : ι) :
    IsOneHot (Pi.single (M := fun _ => F) a (1 : F)) :=
  ⟨a, Pi.single_eq_same (M := fun _ => F) a (1 : F),
    fun _ h => Pi.single_eq_of_ne (M := fun _ => F) h (1 : F)⟩

/-- A one-hot vector over a nontrivial semiring has a unique active address. -/
theorem IsOneHot.unique_addr {ι F : Type*} [Semiring F] [Nontrivial F] {v : ι → F} {a b : ι}
    (ha : v a = 1 ∧ ∀ k, k ≠ a → v k = 0) (hb : v b = 1) : b = a := by
  by_contra hne
  exact one_ne_zero (hb.symm.trans (ha.2 b hne))

/-- Inner product of a one-hot vector at `a` with any function `f` selects `f a`. -/
theorem IsOneHot.sum_mul {ι F : Type*} [Fintype ι] [Semiring F] {v : ι → F} {a : ι}
    (ha : v a = 1 ∧ ∀ k, k ≠ a → v k = 0) (f : ι → F) :
    ∑ k : ι, v k * f k = f a := by
  rw [Finset.sum_eq_single a (fun k _ hne => by simp [ha.2 k hne])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp [ha.1]

/-- Every one-hot vector sums to `1`. -/
theorem IsOneHot.sum_eq_one {ι F : Type*} [Fintype ι] [Semiring F] {v : ι → F}
    (hv : IsOneHot v) : ∑ k : ι, v k = 1 := by
  obtain ⟨a, ha⟩ := hv
  simpa only [mul_one] using IsOneHot.sum_mul ha (fun _ => (1 : F))

/-- Every entry of a one-hot vector is Boolean (`v k * (v k - 1) = 0`). -/
theorem IsOneHot.boolean {ι F : Type*} [Ring F] {v : ι → F}
    (hv : IsOneHot v) (k : ι) : v k * (v k - 1) = 0 := by
  obtain ⟨a, ha1, ha0⟩ := hv
  by_cases h : k = a
  · subst h
    simp [ha1]
  · simp [ha0 k h]

/-- **Twist & Shout large-characteristic one-hot characterization**: over any integral domain `F`
with `ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F`, Booleanity plus Hamming-weight-1 is
equivalent to `IsOneHot`. -/
theorem isOneHot_iff_boolean_and_sum_eq_one {ι F : Type*} [Fintype ι] [CommRing F] [IsDomain F]
    (hchar : ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F) (v : ι → F) :
    IsOneHot v ↔ (∀ k, v k * (v k - 1) = 0) ∧ ∑ k, v k = 1 := by
  classical
  refine ⟨fun hv => ⟨hv.boolean, hv.sum_eq_one⟩, ?_⟩
  rintro ⟨hbool, hsum⟩
  have h01 : ∀ k, v k = 0 ∨ v k = 1 := fun k =>
    (mul_eq_zero.mp (hbool k)).imp id sub_eq_zero.mp
  let S : Finset ι := Finset.univ.filter fun k => v k = 1
  have hsumS : ∑ k : ι, v k = (S.card : F) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h01 k with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcardCast : (S.card : F) = 1 := hsumS.symm.trans hsum
  have hcardEq : S.card = 1 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero] at hcardCast
      exact one_ne_zero hcardCast.symm
    · have hge2 : 2 ≤ S.card := by omega
      have hsub : ((S.card - 1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega), hcardCast, Nat.cast_one, sub_self]
      rcases hchar with hchar0 | hle
      · have : CharP F 0 := hchar0 ▸ ringChar.charP F
        have : CharZero F := CharP.charP_to_charZero F
        have : S.card - 1 = 0 := Nat.cast_eq_zero.mp hsub
        omega
      · have hdvd : ringChar F ∣ S.card - 1 := (ringChar.spec F (S.card - 1)).mp hsub
        have hlt : S.card - 1 < ringChar F :=
          lt_of_lt_of_le (by omega) ((Finset.card_le_univ S).trans hle)
        have : S.card - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
  obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hcardEq
  have haMem : a ∈ S := hSa ▸ Finset.mem_singleton_self a
  have ha1 : v a = 1 := (Finset.mem_filter.mp haMem).2
  refine ⟨a, ha1, fun k hne => ?_⟩
  rcases h01 k with h0 | h1
  · exact h0
  · have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
    rw [hSa, Finset.mem_singleton] at hmem
    exact absurd hmem hne

/-- Deterministic extraction of the active address from a vector `v : ι → F`: chooses an index
`a` with `v a = 1` when one exists, and an arbitrary default index otherwise. -/
@[expose] noncomputable def extractOneHot {ι F : Type*} [Nonempty ι] [One F] (v : ι → F) : ι :=
  letI := Classical.propDecidable (∃ a : ι, v a = 1)
  if h : ∃ a : ι, v a = 1 then h.choose else Classical.arbitrary ι

/-- When `v` is one-hot over a nontrivial semiring, `extractOneHot v` recovers its unique active
address. -/
theorem extractOneHot_spec {ι F : Type*} [Nonempty ι] [Semiring F] [Nontrivial F]
    {v : ι → F} (hv : IsOneHot v) :
    v (extractOneHot v) = 1 ∧ ∀ k, k ≠ extractOneHot v → v k = 0 := by
  obtain ⟨a, ha⟩ := hv
  have hex : ∃ b : ι, v b = 1 := ⟨a, ha.1⟩
  have hval : extractOneHot v = hex.choose := by
    simp only [extractOneHot, dite_eq_left hex]
  have heq : extractOneHot v = a := by
    rw [hval]
    exact IsOneHot.unique_addr ha hex.choose_spec
  rwa [heq]

end OneHotAlgebra

/-! ### Section 3: `d`-Dimensional Tensor Address Decomposition -/

section TensorDecomposition

variable {F : Type*}

/-- The `d`-dimensional virtual tensor-product address indicator
`ra(k, j) = ∏ i : Fin d, chunks i (k i) j`. -/
@[expose] def tensorAddr [CommSemiring F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (k : AddrIdx d c) (j : CycleIdx t) : F :=
  ∏ i : Fin d, chunks i (k i) j

/-- Honest `d`-chunk one-hot tables for an address sequence `addr : CycleIdx t → AddrIdx d c`. -/
@[expose] def honestChunkTable [Zero F] [One F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) : ChunkTable F d c t :=
  fun i k j => Pi.single (M := fun _ => F) (addr j i) (1 : F) k

/-- All `m` chunk tables take Boolean values at every address chunk and cycle. -/
@[expose] def AllChunksBoolean [Ring F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i k j, chunks i k j * (chunks i k j - 1) = 0

/-- All `m` chunk tables have Hamming weight `1` at every cycle. -/
@[expose] def AllChunksHammingOne [Semiring F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i j, ∑ k : ChunkIdx c, chunks i k j = 1

/-- Every chunk table `chunks i` is one-hot at every cycle `j`. -/
@[expose] def AllChunksOneHot [Zero F] [One F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i j, IsOneHot fun k => chunks i k j

/-- Extracting the `d`-chunk address at cycle `j` from a `d`-chunk table. -/
@[expose] noncomputable def extractTensorAddr [One F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (j : CycleIdx t) : AddrIdx d c :=
  fun i => extractOneHot (fun k => chunks i k j)

/-- Honest chunk tables are one-hot at every chunk and cycle. -/
theorem allChunksOneHot_honestChunkTable [Zero F] [One F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) :
    AllChunksOneHot (honestChunkTable (F := F) addr) :=
  fun i j => isOneHot_piSingle (addr j i)

/-- Tensor product of honest chunk tables equals the full one-hot address indicator. -/
@[simp, scoped grind =]
theorem tensorAddr_honestChunkTable [CommSemiring F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) (k : AddrIdx d c) (j : CycleIdx t) :
    tensorAddr (honestChunkTable (F := F) addr) k j =
      Pi.single (M := fun _ => F) (addr j) (1 : F) k := by
  unfold tensorAddr honestChunkTable
  by_cases h : k = addr j
  · subst h
    simp
  · rw [Pi.single_eq_of_ne (M := fun _ => F) h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Pi.single_eq_of_ne (M := fun _ => F) hi (1 : F))

/-- Under `ringChar F = 0 ∨ 2 ^ c ≤ ringChar F`, `AllChunksOneHot` is equivalent to
`AllChunksBoolean ∧ AllChunksHammingOne`. -/
theorem allChunksOneHot_iff [CommRing F] [IsDomain F] {m c t : ℕ}
    (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F) (chunks : ChunkTable F m c t) :
    AllChunksOneHot chunks ↔ AllChunksBoolean chunks ∧ AllChunksHammingOne chunks := by
  have hcard : Fintype.card (ChunkIdx c) = 2 ^ c := by
    simp [ChunkIdx]
  have hchar' : ringChar F = 0 ∨ Fintype.card (ChunkIdx c) ≤ ringChar F := hcard ▸ hchar
  constructor
  · intro h
    exact ⟨fun i k j => (h i j).boolean k, fun i j => (h i j).sum_eq_one⟩
  · rintro ⟨hb, hh⟩ i j
    exact (isOneHot_iff_boolean_and_sum_eq_one hchar' _).mpr ⟨fun k => hb i k j, hh i j⟩

/-- Tensor product of one-hot chunk slices at cycle `j` is one-hot at the combined address. -/
theorem isOneHot_tensorAddr [CommSemiring F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} {j : CycleIdx t} {a : AddrIdx d c}
    (h : ∀ i : Fin d, chunks i (a i) j = 1 ∧ ∀ k, k ≠ a i → chunks i k j = 0) :
    tensorAddr chunks a j = 1 ∧ ∀ k, k ≠ a → tensorAddr chunks k j = 0 := by
  refine ⟨Finset.prod_eq_one fun i _ => (h i).1, fun k hne => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((h i).2 (k i) hi)

/-- When all chunks are one-hot over a nontrivial commutative semiring, `tensorAddr chunks · j` is
one-hot at `extractTensorAddr chunks j`. -/
theorem tensorAddr_extractTensorAddr [CommSemiring F] [Nontrivial F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} (h : AllChunksOneHot chunks) (j : CycleIdx t) :
    tensorAddr chunks (extractTensorAddr chunks j) j = 1 ∧
      ∀ k, k ≠ extractTensorAddr chunks j → tensorAddr chunks k j = 0 :=
  isOneHot_tensorAddr fun i => extractOneHot_spec (h i j)

/-- Summing a function `f` against a one-hot tensor address indicator selects `f` at the extracted
address. -/
theorem sum_tensorAddr_mul [CommSemiring F] [Nontrivial F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} (h : AllChunksOneHot chunks) (j : CycleIdx t)
    (f : AddrIdx d c → F) :
    ∑ k : AddrIdx d c, tensorAddr chunks k j * f k = f (extractTensorAddr chunks j) :=
  IsOneHot.sum_mul (tensorAddr_extractTensorAddr h j) f

/-- At a fixed Boolean cycle `j`, the multilinear extension of `tensorAddr chunks · j` factors
across the `d` chunk dimensions. -/
theorem eval_mle_tensorAddr_at_cycle [CommRing F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (rK : Fin d → Fin c → F) (j : CycleIdx t) :
    eval (blocksEquiv.symm rK) (multilinearExtension fun k : Fin (d * c) → Bool =>
        tensorAddr chunks (block k) j) =
      ∏ i : Fin d, eval (rK i) (multilinearExtension fun ki => chunks i ki j) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly,
    ← (blocksEquiv (α := Bool) (m := d) (k := c)).symm.sum_comp]
  simp_rw [eval_multilinearExtension_eq_sum_eqPoly]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [block_blocksEquiv_symm, bitPoint_blocksEquiv_symm, eval_eqPoly_blocksEquiv_symm,
    tensorAddr, Finset.prod_mul_distrib]

/-- **Shout/Twist tensor virtualization identity**: the joint multilinear extension of the
`d`-dimensional tensor address table `tensorAddr chunks` at `(rK, rJ)` equals the `eqPoly`-weighted
sum over Boolean cycles `j` of the product of the `d` chunk MLEs at `(rK i, j)`. -/
theorem eval_mle_tensorAddr_eq_sum_cycle [CommRing F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (rK : Fin d → Fin c → F) (rJ : Fin t → F) :
    eval (Fin.append (blocksEquiv.symm rK) rJ)
        (multilinearExtension fun z : BitString (d * c + t) =>
          tensorAddr chunks (block (fstBits z)) (sndBits z)) =
      ∑ j : CycleIdx t,
        eval (bitPoint (R := F) j) (eqPoly rJ) *
          ∏ i : Fin d, eval (Fin.append (rK i) (bitPoint (R := F) j))
            (multilinearExtension fun z : BitString (c + t) =>
              chunks i (fstBits z) (sndBits z)) := by
  rw [eval_multilinearExtension_curry_left, eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fstBits_append, sndBits_append]
  rw [eval_mle_tensorAddr_at_cycle, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_left, eval_multilinearExtension]
  simp only [fstBits_append, sndBits_append]

end TensorDecomposition

/-! ### Section 4: Multilinear Chunk Oracle Interface -/

section ChunkOracle

/-- Query to a family of `m` chunk multilinear polynomials: selects chunk index `chunk` and
evaluation point `point : Fin (c + t) → F`. -/
structure ChunkQuery (F : Type) (m c t : ℕ) where
  /-- Which chunk polynomial `i ∈ Fin m` to evaluate. -/
  chunk : Fin m
  /-- The multilinear evaluation point `(r_k, r_j) ∈ F^(c + t)`. -/
  point : Fin (c + t) → F

/-- Multilinear evaluation oracle interface for a family of `m` chunk tables `ChunkTable F m c t`:
the verifier may only query multilinear evaluations `chunks̃_i(pt)` at chosen `(i, pt)`. -/
@[expose] noncomputable def chunkMleOracleInterface (F : Type) [CommRing F] (m c t : ℕ) :
    OracleInterface (ChunkTable F m c t) where
  Query := ChunkQuery F m c t
  Response _ := F
  answer chunks q :=
    eval q.point (multilinearExtension fun z : BitString (c + t) =>
      chunks q.chunk (fstBits z) (sndBits z))

end ChunkOracle

/-! ### Section 5: Batched Booleanity Check Reduction -/

section BoolCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Challenges sampled in the batching stage of the Booleanity check: linear weights across the `m`
chunks and a random zero-check point on `F^(c + t)`. -/
structure BoolBatchParam (F : Type) (m c t : ℕ) where
  /-- Random linear combination weights across the `m` chunk tables. -/
  weights : Fin m → F
  /-- Random zero-check point on `F^(c + t)`. -/
  point : Fin (c + t) → F

/-- Round specification for the challenge-sampling stage of the Booleanity check. -/
abbrev boolBatchSpec (F : Type) (m c t : ℕ) : Spec :=
  [.verifier (Fin m → F), .verifier (Fin (c + t) → F)]

/-- Output statement of the Booleanity check: batching parameters together with the final sumcheck
evaluation claim at a random point `r' : Fin (c + t) → F`. -/
abbrev BoolCheckEnd (F : Type) (m c t : ℕ) : Type :=
  Σ _ : BoolBatchParam F m c t, Sumcheck.Claim F (c + t)

/-- Combined round specification of the Booleanity check: challenge sampling followed by `c + t`
rounds of degree-3 sumcheck. -/
abbrev boolCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  boolBatchSpec F m c t ++ iterSpec (fun _ => Sumcheck.roundSpec F) (c + t)

private abbrev BoolCheckStart (F : Type) (m c t : ℕ) : Type :=
  Σ _ : BoolBatchParam F m c t, Sumcheck.Claim F 0

private def boolResid (chunks : ChunkTable F m c t) (γ : Fin m → F)
    (x : BitString (c + t)) : F :=
  ∑ i : Fin m, γ i * (chunks i (fstBits x) (sndBits x) * (chunks i (fstBits x) (sndBits x) - 1))

private noncomputable def boolSumcheckPoly (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) : MvPolynomial (Fin (c + t)) F :=
  eqPoly param.point *
    ∑ i : Fin m, C (param.weights i) *
      (multilinearExtension (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) *
        (multilinearExtension (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) - 1))

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_boolSumcheckPoly_le (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (v : Fin (c + t)) :
    (boolSumcheckPoly chunks param).degreeOf v ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one param.point v
  have hsum : (∑ i : Fin m, C (param.weights i) *
      (multilinearExtension (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) *
        (multilinearExtension
          (fun z : BitString (c + t) =>
            chunks i (fstBits z) (sndBits z)) - 1))).degreeOf v ≤ 2 := by
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
    have hM := degreeOf_multilinearExtension_le_one
      (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) v
    have hsub : (multilinearExtension
        (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) - 1).degreeOf v ≤ 1 := by
      refine (degreeOf_sub_le v _ _).trans (max_le hM ?_)
      rw [← C_1, degreeOf_C]
      exact Nat.zero_le 1
    have hmul : (multilinearExtension
          (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) *
        (multilinearExtension
          (fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) - 1)).degreeOf v ≤ 2 :=
      (degreeOf_mul_le v _ _).trans (by omega)
    exact (degreeOf_C_mul_le _ _ _).trans hmul
  exact (degreeOf_mul_le v _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_boolSumcheckPoly_zero (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (boolSumcheckPoly chunks param) r0 =
      eval param.point (multilinearExtension (boolResid chunks param.weights)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [boolSumcheckPoly, boolResid, map_mul, map_sum, eval_C, map_sub, map_one,
    eval_multilinearExtension, mul_comm]

/-- Final evaluation target of the Booleanity check in terms of the `m` chunk polynomial
evaluations at `claim.challenges`. -/
@[expose] noncomputable def boolCheckTarget (chunks : ChunkTable F m c t)
    (out : BoolCheckEnd F m c t) : Prop :=
  let ⟨param, claim⟩ := out
  eval claim.challenges (eqPoly param.point) *
    ∑ i : Fin m, param.weights i *
      (eval claim.challenges (multilinearExtension fun z : BitString (c + t) =>
          chunks i (fstBits z) (sndBits z)) *
        (eval claim.challenges (multilinearExtension fun z : BitString (c + t) =>
          chunks i (fstBits z) (sndBits z)) - 1)) =
    claim.value

omit [Fintype F] [DecidableEq F] in
private lemma eval_boolSumcheckPoly_eq (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (r : Fin (c + t) → F) :
    eval r (boolSumcheckPoly chunks param) =
      eval r (eqPoly param.point) *
        ∑ i : Fin m, param.weights i *
          (eval r (multilinearExtension fun z : BitString (c + t) =>
              chunks i (fstBits z) (sndBits z)) *
            (eval r (multilinearExtension fun z : BitString (c + t) =>
              chunks i (fstBits z) (sndBits z)) - 1)) := by
  simp only [boolSumcheckPoly, map_mul, map_sum, eval_C, map_sub, map_one]

private noncomputable def boolBatchStep (F : Type) [Field F] [Fintype F] (m c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (boolBatchSpec F m c t)
      Unit Unit (BoolCheckStart F m c t) Unit where
  prover _ _ :=
    pure (show (Fin m → F) →
        ProbOracleComp OracleSpec.empty
          ((Fin (c + t) → F) → ProbOracleComp OracleSpec.empty (BoolCheckStart F m c t × Unit)) from
      fun γ => pure fun rx => pure (⟨⟨γ, rx⟩, ⟨Fin.elim0, 0⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin m → F), ProbComp.uniform (Fin (c + t) → F), ())
      decide := fun _ ⟨γ, rx, _⟩ => pure (some ⟨⟨γ, rx⟩, ⟨Fin.elim0, 0⟩⟩) }

omit [DecidableEq F] in
private theorem boolBatchStep_complete (chunks : ChunkTable F m c t) :
    (boolBatchStep F m c t).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks x.1) 0)) 0 := by
  intro _ _ hbool
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [boolBatchStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => ?_
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun rx => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0
  rw [partialSum_boolSumcheckPoly_zero]
  have hzero : boolResid chunks γ = 0 := by
    funext x
    exact Finset.sum_eq_zero fun i _ => by simp [hbool i (fstBits x) (sndBits x)]
  rw [show multilinearExtension (boolResid chunks γ) = 0 from
    (multilinearExtension_eq_zero_iff _).mpr (fun x => congrFun hzero x), map_zero]

omit [DecidableEq F] in
private theorem boolBatchStep_rbrSound (chunks : ChunkTable F m c t) :
    (boolBatchStep F m c t).verifier.RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {x | x.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks x.1) 0)}
      (1 / (Fintype.card F : ℝ≥0∞), ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => AllChunksBoolean chunks
    | some (γ, none) => ∀ x, boolResid chunks γ x = 0
    | some (γ, some (rx, _)) => Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0,
    fun _ hnb h => hnb h, fun _ =>
      ⟨fun hnb => ?_, fun γ => ⟨fun hS => ?_, fun rx hS ⟨y, hy, hout⟩ => ?_⟩⟩⟩
  · change (ProbComp.eval (ProbComp.uniform (Fin m → F))).toOuterMeasure
        {γ | ∀ x, boolResid chunks γ x = 0} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    have hex : ∃ i₀ k₀ j₀, chunks i₀ k₀ j₀ * (chunks i₀ k₀ j₀ - 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnb hall
    obtain ⟨i₀, k₀, j₀, hne⟩ := hex
    let x₀ : BitString (c + t) := Fin.append k₀ j₀
    have hsub : {γ : Fin m → F | ∀ x, boolResid chunks γ x = 0} ⊆
        {γ : Fin m → F | ∑ i : Fin m, γ i *
          (chunks i (fstBits x₀) (sndBits x₀) * (chunks i (fstBits x₀) (sndBits x₀) - 1)) = 0} :=
      fun γ hγ => hγ x₀
    have hne' : chunks i₀ (fstBits x₀) (sndBits x₀) *
        (chunks i₀ (fstBits x₀) (sndBits x₀) - 1) ≠ 0 := by
      simpa only [x₀, fstBits_append, sndBits_append] using hne
    rw [ProbComp.eval_uniform]
    exact (MeasureTheory.measure_mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq_zero hne')
  · change (ProbComp.eval (ProbComp.uniform (Fin (c + t) → F))).toOuterMeasure
        {rx | Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0} ≤
      ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F
    have hne : multilinearExtension (boolResid chunks γ) ≠ 0 := by
      intro h0
      exact hS ((multilinearExtension_eq_zero_iff _).mp h0)
    have hset : {rx : Fin (c + t) → F |
          Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0} =
        {rx | eval rx (multilinearExtension (boolResid chunks γ)) = 0} := by
      ext rx
      simp only [Set.mem_ofPred_eq, partialSum_boolSumcheckPoly_zero]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin (c + t)))
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

private noncomputable def boolCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (boolCheckSpec F m c t) Unit (BoolCheckEnd F m c t) :=
  (boolBatchStep F m c t).verifier.append
    (Sumcheck.bundleVerifier F (BoolBatchParam F m c t) 3 (c + t))

private noncomputable def boolCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (boolCheckSpec F m c t)
      Unit Unit (BoolCheckEnd F m c t) Unit :=
  (boolBatchStep F m c t).append (Sumcheck.bundleRounds 3 (boolSumcheckPoly chunks) (c + t))

private theorem boolCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (boolCheckCore chunks).verifier = boolCheckCoreVerifier F m c t := by
  simp only [boolCheckCore, boolCheckCoreVerifier, Reduction.append, Sumcheck.bundleRounds_verifier]

private noncomputable def boolCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (boolCheckSpec F m c t) :=
  PerChallenge.append _ _
    (1 / (Fintype.card F : ℝ≥0∞), ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F, ())
    (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) (c + t))

omit [DecidableEq F] in
private theorem sum_boolCheckCoreRbrError :
    PerChallenge.sum (boolCheckSpec F m c t) (boolCheckCoreRbrError F m c t) =
      ((4 * (c + t) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [boolCheckCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma mem_boolEndLang_iff (chunks : ChunkTable F m c t) (out : BoolCheckEnd F m c t) :
    out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t)) ↔
      boolCheckTarget chunks out := by
  rcases out with ⟨param, claim⟩
  simp only [language, Sumcheck.rel, Sumcheck.partialSum_self, Set.mem_ofPred_eq,
    eval_boolSumcheckPoly_eq, boolCheckTarget, exists_const]

private theorem boolCheckCore_complete (chunks : ChunkTable F m c t) :
    (boolCheckCore chunks).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun out _ => boolCheckTarget chunks out) 0 := by
  have hsc := Sumcheck.bundleRounds_complete 3 (le_rfl (a := c + t)) (boolSumcheckPoly chunks)
    (degreeOf_boolSumcheckPoly_le chunks)
  have hAll : (boolCheckCore chunks).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun out _ => out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))) 0 := by
    unfold boolCheckCore
    simpa only [add_zero] using (boolBatchStep_complete chunks).append hsc
  simpa only [mem_boolEndLang_iff] using hAll

private theorem boolCheckCore_rbrSound (chunks : ChunkTable F m c t) :
    (boolCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {out | boolCheckTarget chunks out}
      (boolCheckCoreRbrError F m c t) := by
  have hsc := Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := c + t)) (boolSumcheckPoly chunks)
    (degreeOf_boolSumcheckPoly_le chunks)
  have hAll : (boolCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {out | out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))}
      (boolCheckCoreRbrError F m c t) := by
    rw [← boolCheckCore_verifier_eq chunks]
    exact (boolBatchStep_rbrSound chunks).append hsc
  have hlang : {out : BoolCheckEnd F m c t |
        out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))} =
      {out | boolCheckTarget chunks out} :=
    Set.ext (mem_boolEndLang_iff chunks)
  rwa [← hlang]

end BoolCheck

/-! ### Section 6: Batched Hamming-Weight-1 Check Reduction -/

section HammingCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Challenges sampled in the batching stage of the Hamming-weight-1 check: linear weights across
the `m` chunks and a random cycle point on `F^t`. -/
structure HammingBatchParam (F : Type) (m t : ℕ) where
  /-- Random linear combination weights across the `m` chunk tables. -/
  weights : Fin m → F
  /-- Random cycle evaluation point on `F^t`. -/
  cyclePoint : Fin t → F

/-- Round specification for the challenge-sampling stage of the Hamming-weight-1 check. -/
abbrev hammingBatchSpec (F : Type) (m t : ℕ) : Spec :=
  [.verifier (Fin m → F), .verifier (Fin t → F)]

/-- Output statement of the Hamming-weight-1 check: batching parameters together with the final
sumcheck evaluation claim at a random chunk address point `rK : Fin c → F`. -/
abbrev HammingCheckEnd (F : Type) (m c t : ℕ) : Type :=
  Σ _ : HammingBatchParam F m t, Sumcheck.Claim F c

/-- Combined round specification of the Hamming-weight-1 check: challenge sampling followed by `c`
rounds of degree-1 sumcheck. -/
abbrev hammingCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  hammingBatchSpec F m t ++ iterSpec (fun _ => Sumcheck.roundSpec F) c

private abbrev HammingCheckStart (F : Type) (m t : ℕ) : Type :=
  Σ _ : HammingBatchParam F m t, Sumcheck.Claim F 0

private def hammingResid (chunks : ChunkTable F m c t) (γ : Fin m → F) (j : CycleIdx t) : F :=
  ∑ i : Fin m, γ i * ((∑ k : ChunkIdx c, chunks i k j) - 1)

private noncomputable def chunkPartialAtCycle (M : ChunkIdx c → CycleIdx t → F)
    (rJ : Fin t → F) : MvPolynomial (Fin c) F :=
  multilinearExtension fun k => eval rJ (multilinearExtension fun j => M k j)

private noncomputable def hammingSumcheckPoly (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) : MvPolynomial (Fin c) F :=
  ∑ i : Fin m, C (param.weights i) * chunkPartialAtCycle (chunks i) param.cyclePoint

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_hammingSumcheckPoly_le (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (v : Fin c) :
    (hammingSumcheckPoly chunks param).degreeOf v ≤ 1 := by
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ v)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_hammingSumcheckPoly_sub (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (hammingSumcheckPoly chunks param) r0 - ∑ i : Fin m, param.weights i =
      eval param.cyclePoint (multilinearExtension (hammingResid chunks param.weights)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    eval_multilinearExtension_eq_sum_eqPoly]
  simp only [hammingSumcheckPoly, chunkPartialAtCycle, map_sum, map_mul, eval_C,
    eval_multilinearExtension, eval_multilinearExtension_eq_sum_eqPoly, hammingResid,
    Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc param.weights i *
          ∑ j : CycleIdx t, ∑ k : ChunkIdx c,
            chunks i k j * eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) -
          param.weights i
      = param.weights i *
          ((∑ j : CycleIdx t, (∑ k : ChunkIdx c, chunks i k j) *
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)) -
            ∑ j : CycleIdx t, eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)) := by
        simp_rw [Finset.sum_mul, sum_eval_eqPoly_bitPoint]
        ring
    _ = ∑ j : CycleIdx t,
          param.weights i * ((∑ k : ChunkIdx c, chunks i k j) - 1) *
            eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- Final evaluation target of the Hamming-weight-1 check in terms of the `m` chunk polynomial
evaluations at `(claim.challenges, param.cyclePoint)`. -/
@[expose] noncomputable def hammingCheckTarget (chunks : ChunkTable F m c t)
    (out : HammingCheckEnd F m c t) : Prop :=
  let ⟨param, claim⟩ := out
  ∑ i : Fin m, param.weights i *
      eval (Fin.append claim.challenges param.cyclePoint)
        (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) =
    claim.value

omit [Fintype F] [DecidableEq F] in
private lemma eval_hammingSumcheckPoly_eq (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (rK : Fin c → F) :
    eval rK (hammingSumcheckPoly chunks param) =
      ∑ i : Fin m, param.weights i *
        eval (Fin.append rK param.cyclePoint)
          (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) := by
  simp only [hammingSumcheckPoly, chunkPartialAtCycle, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_right]
  simp only [fstBits_append, sndBits_append]

private noncomputable def hammingBatchStep (F : Type) [Field F] [Fintype F] (m t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (hammingBatchSpec F m t)
      Unit Unit (HammingCheckStart F m t) Unit where
  prover _ _ :=
    pure (show (Fin m → F) →
        ProbOracleComp OracleSpec.empty
          ((Fin t → F) → ProbOracleComp OracleSpec.empty (HammingCheckStart F m t × Unit)) from
      fun γ => pure fun rJ => pure (⟨⟨γ, rJ⟩, ⟨Fin.elim0, ∑ i : Fin m, γ i⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin m → F), ProbComp.uniform (Fin t → F), ())
      decide := fun _ ⟨γ, rJ, _⟩ => pure (some ⟨⟨γ, rJ⟩, ⟨Fin.elim0, ∑ i : Fin m, γ i⟩⟩) }

omit [DecidableEq F] in
private theorem hammingBatchStep_complete (chunks : ChunkTable F m c t) :
    (hammingBatchStep F m t).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks x.1) 0)) 0 := by
  intro _ _ hham
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [hammingBatchStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => ?_
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun rJ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 = ∑ i : Fin m, γ i
  rw [← sub_eq_zero, partialSum_hammingSumcheckPoly_sub]
  have hzero : hammingResid chunks γ = 0 := by
    funext j
    exact Finset.sum_eq_zero fun i _ => by simp [hham i j]
  rw [show multilinearExtension (hammingResid chunks γ) = 0 from
    (multilinearExtension_eq_zero_iff _).mpr (fun j => congrFun hzero j), map_zero]

omit [DecidableEq F] in
private theorem hammingBatchStep_rbrSound (chunks : ChunkTable F m c t) :
    (hammingBatchStep F m t).verifier.RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {x | x.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks x.1) 0)}
      (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => AllChunksHammingOne chunks
    | some (γ, none) => ∀ j, hammingResid chunks γ j = 0
    | some (γ, some (rJ, _)) =>
        Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 = ∑ i : Fin m, γ i,
    fun _ hnh h => hnh h, fun _ =>
      ⟨fun hnh => ?_, fun γ => ⟨fun hS => ?_, fun rJ hS ⟨y, hy, hout⟩ => ?_⟩⟩⟩
  · change (ProbComp.eval (ProbComp.uniform (Fin m → F))).toOuterMeasure
        {γ | ∀ j, hammingResid chunks γ j = 0} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    have hex : ∃ i₀ j₀, (∑ k : ChunkIdx c, chunks i₀ k j₀) - 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnh fun i j => sub_eq_zero.mp (hall i j)
    obtain ⟨i₀, j₀, hne⟩ := hex
    have hsub : {γ : Fin m → F | ∀ j, hammingResid chunks γ j = 0} ⊆
        {γ : Fin m → F | ∑ i : Fin m, γ i * ((∑ k : ChunkIdx c, chunks i k j₀) - 1) = 0} :=
      fun γ hγ => hγ j₀
    rw [ProbComp.eval_uniform]
    exact (MeasureTheory.measure_mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq_zero hne)
  · change (ProbComp.eval (ProbComp.uniform (Fin t → F))).toOuterMeasure
        {rJ | Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 =
          ∑ i : Fin m, γ i} ≤ (t : ℝ≥0∞) / Fintype.card F
    have hne : multilinearExtension (hammingResid chunks γ) ≠ 0 := by
      intro h0
      exact hS ((multilinearExtension_eq_zero_iff _).mp h0)
    have hset : {rJ : Fin t → F |
          Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 =
            ∑ i : Fin m, γ i} =
        {rJ | eval rJ (multilinearExtension (hammingResid chunks γ)) = 0} := by
      ext rJ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sub_eq_zero,
        partialSum_hammingSumcheckPoly_sub]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin t))
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

private noncomputable def hammingCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (hammingCheckSpec F m c t) Unit (HammingCheckEnd F m c t) :=
  (hammingBatchStep F m t).verifier.append
    (Sumcheck.bundleVerifier F (HammingBatchParam F m t) 1 c)

private noncomputable def hammingCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (hammingCheckSpec F m c t)
      Unit Unit (HammingCheckEnd F m c t) Unit :=
  (hammingBatchStep F m t).append (Sumcheck.bundleRounds 1 (hammingSumcheckPoly chunks) c)

private theorem hammingCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (hammingCheckCore chunks).verifier = hammingCheckCoreVerifier F m c t := by
  simp only [hammingCheckCore, hammingCheckCoreVerifier, Reduction.append,
    Sumcheck.bundleRounds_verifier]

private noncomputable def hammingCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (hammingCheckSpec F m c t) :=
  PerChallenge.append _ _
    (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ())
    (PerChallenge.iterate (fun _ => (((1 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) c)

omit [DecidableEq F] in
private theorem sum_hammingCheckCoreRbrError :
    PerChallenge.sum (hammingCheckSpec F m c t) (hammingCheckCoreRbrError F m c t) =
      ((c + t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [hammingCheckCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma mem_hammingEndLang_iff (chunks : ChunkTable F m c t)
    (out : HammingCheckEnd F m c t) :
    out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c) ↔
      hammingCheckTarget chunks out := by
  rcases out with ⟨param, claim⟩
  simp only [language, Sumcheck.rel, Sumcheck.partialSum_self, Set.mem_ofPred_eq,
    eval_hammingSumcheckPoly_eq, hammingCheckTarget, exists_const]

private theorem hammingCheckCore_complete (chunks : ChunkTable F m c t) :
    (hammingCheckCore chunks).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun out _ => hammingCheckTarget chunks out) 0 := by
  have hsc := Sumcheck.bundleRounds_complete 1 (le_rfl (a := c)) (hammingSumcheckPoly chunks)
    (degreeOf_hammingSumcheckPoly_le chunks)
  have hAll : (hammingCheckCore chunks).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun out _ => out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)) 0 := by
    unfold hammingCheckCore
    simpa only [add_zero] using (hammingBatchStep_complete chunks).append hsc
  simpa only [mem_hammingEndLang_iff] using hAll

private theorem hammingCheckCore_rbrSound (chunks : ChunkTable F m c t) :
    (hammingCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {out | hammingCheckTarget chunks out}
      (hammingCheckCoreRbrError F m c t) := by
  have hsc := Sumcheck.bundleRounds_rbrSound 1 (le_rfl (a := c)) (hammingSumcheckPoly chunks)
    (degreeOf_hammingSumcheckPoly_le chunks)
  have hAll : (hammingCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {out | out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)}
      (hammingCheckCoreRbrError F m c t) := by
    rw [← hammingCheckCore_verifier_eq chunks]
    exact (hammingBatchStep_rbrSound chunks).append hsc
  have hlang : {out : HammingCheckEnd F m c t |
        out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)} =
      {out | hammingCheckTarget chunks out} :=
    Set.ext (mem_hammingEndLang_iff chunks)
  rwa [← hlang]

end HammingCheck

/-! ### Section 7: Combined One-Hot Check Core (`oneHotCheckCore`) -/

section OneHotCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Combined round specification of `oneHotCheckCore`: batched Booleanity followed by batched
Hamming-weight-1 check. -/
abbrev oneHotCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  boolCheckSpec F m c t ++ hammingCheckSpec F m c t

/-- Output statement of `oneHotCheckCore`: Booleanity evaluation target and Hamming-weight-1
evaluation target. -/
abbrev OneHotCheckEnd (F : Type) (m c t : ℕ) : Type :=
  BoolCheckEnd F m c t × HammingCheckEnd F m c t

/-- Combined output evaluation target for `oneHotCheckCore`. -/
@[expose] noncomputable def oneHotCheckTarget (chunks : ChunkTable F m c t)
    (out : OneHotCheckEnd F m c t) : Prop :=
  boolCheckTarget chunks out.1 ∧ hammingCheckTarget chunks out.2

/-- Witness-independent verifier for `oneHotCheckCore`. -/
noncomputable def oneHotCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (oneHotCheckSpec F m c t) (Unit × Unit) (OneHotCheckEnd F m c t) :=
  (boolCheckCoreVerifier F m c t).seqProd (hammingCheckCoreVerifier F m c t)

/-- Combined batched one-hot check core reduction. -/
noncomputable def oneHotCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (oneHotCheckSpec F m c t)
      (Unit × Unit) (Unit × Unit) (OneHotCheckEnd F m c t) (Unit × Unit) :=
  (boolCheckCore chunks).seqProd (hammingCheckCore chunks)

/-- The verifier of `oneHotCheckCore chunks` is identically `oneHotCheckCoreVerifier F m c t`. -/
theorem oneHotCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (oneHotCheckCore chunks).verifier = oneHotCheckCoreVerifier F m c t := by
  simp only [oneHotCheckCore, oneHotCheckCoreVerifier, Reduction.seqProd, Verifier.seqProd,
    Reduction.append, Reduction.liftFirst, Reduction.liftSecond,
    boolCheckCore_verifier_eq, hammingCheckCore_verifier_eq]

/-- Per-challenge round-by-round soundness error profile of `oneHotCheckCore`. -/
noncomputable def oneHotCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (oneHotCheckSpec F m c t) :=
  PerChallenge.append _ _ (boolCheckCoreRbrError F m c t) (hammingCheckCoreRbrError F m c t)

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `oneHotCheckCore`: `(5 * c + 5 * t + 2) / |F|`. -/
theorem sum_oneHotCheckCoreRbrError :
    PerChallenge.sum (oneHotCheckSpec F m c t) (oneHotCheckCoreRbrError F m c t) =
      ((5 * c + 5 * t + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [oneHotCheckCoreRbrError, PerChallenge.sum_append, sum_boolCheckCoreRbrError,
    sum_hammingCheckCoreRbrError]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Perfect completeness of `oneHotCheckCore` whenever `AllChunksOneHot chunks`. -/
theorem oneHotCheckCore_complete (chunks : ChunkTable F m c t) :
    (oneHotCheckCore chunks).Complete World.plain
      (fun _ _ => AllChunksOneHot chunks)
      (fun out _ => oneHotCheckTarget chunks out) 0 := by
  have hprod := (boolCheckCore_complete chunks).seqProd (hammingCheckCore_complete chunks)
  intro x w hone
  have h1 : AllChunksBoolean chunks := fun i k j => (hone i j).boolean k
  have h2 : AllChunksHammingOne chunks := fun i j => (hone i j).sum_eq_one
  have hrun := hprod x w ⟨h1, h2⟩
  simpa only [oneHotCheckCore, oneHotCheckTarget, relProd, add_zero] using hrun

/-- Round-by-round soundness of `oneHotCheckCoreVerifier F m c t`: whenever `2 ^ c ≤ ringChar F`,
failure of `AllChunksOneHot chunks` propagates to failure of `oneHotCheckTarget chunks` with total
error `(5 * c + 5 * t + 2) / |F|`. -/
theorem oneHotCheckCore_rbrSound (hchar : 2 ^ c ≤ ringChar F)
    (chunks : ChunkTable F m c t) :
    (oneHotCheckCoreVerifier F m c t).RbrSound
      {_u : Unit × Unit | AllChunksOneHot chunks}
      {out | oneHotCheckTarget chunks out}
      (oneHotCheckCoreRbrError F m c t) := by
  have hprod := (boolCheckCore_rbrSound chunks).seqProd (hammingCheckCore_rbrSound chunks)
  have hin : ({_u : Unit | AllChunksBoolean chunks} ×ˢ
        {_u : Unit | AllChunksHammingOne chunks}) =
      {_u : Unit × Unit | AllChunksOneHot chunks} := by
    ext ⟨_, _⟩
    simp only [Set.mem_prod, Set.mem_ofPred_eq, allChunksOneHot_iff (Or.inr hchar)]
  have hout : ({out : BoolCheckEnd F m c t | boolCheckTarget chunks out} ×ˢ
        {out : HammingCheckEnd F m c t | hammingCheckTarget chunks out}) =
      {out | oneHotCheckTarget chunks out} := by
    ext ⟨_, _⟩
    rfl
  unfold oneHotCheckCoreVerifier oneHotCheckCoreRbrError
  simpa only [hin, hout] using hprod

/-- Zero-round adapter pairing an arbitrary statement `x : Stmt` with `((), ())` so
`oneHotCheckCore` can be composed in parallel with a `Stmt`-indexed reduction via `seqProd`. -/
def pairOneHotUnitStep (Stmt : Type) :
    Reduction OracleSpec.empty OracleSpec.empty []
      Stmt Unit ((Unit × Unit) × Stmt) ((Unit × Unit) × Unit) where
  prover x _ := pure ((((), ()), x), (((), ()), ()))
  verifier :=
    { samplers := ()
      decide := fun x _ => pure (some (((), ()), x)) }

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Perfect completeness of `pairOneHotUnitStep`. -/
theorem pairOneHotUnitStep_complete {Stmt : Type} (P : Prop) (Q : Stmt → Prop) :
    (pairOneHotUnitStep Stmt).Complete World.plain
      (fun x _ => P ∧ Q x) (fun y _ => P ∧ Q y.2) 0 := by
  intro x _ ⟨hP, hQ⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [pairOneHotUnitStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, ⟨hP, hQ⟩⟩

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Zero-error round-by-round soundness of `(pairOneHotUnitStep Stmt).verifier`. -/
theorem pairOneHotUnitStep_rbrSound {Stmt : Type} (P : Prop) (Q : Stmt → Prop) :
    (pairOneHotUnitStep Stmt).verifier.RbrSound
      {x | P ∧ Q x} ({_u : Unit × Unit | P} ×ˢ {x | Q x}) () := by
  refine ⟨fun x _ => P ∧ Q x, fun _ hx h => hx h, fun _ hS ⟨_, hy, hout⟩ => ?_⟩
  obtain rfl := Option.some.inj hout
  exact hS hy

end OneHotCheck

/-! ### Section 8: Sharp Small-Characteristic Boundary Witnesses -/

/- Sharpness of `Fintype.card ι ≤ ringChar F` in `isOneHot_iff_boolean_and_sum_eq_one`:
* Over `ZMod 2` on `ChunkIdx 2` (`|ι| = 4 > 2`), `(1, 1, 1, 0)` is Boolean and sums to `1` yet is
  not one-hot.
* Over `ZMod 3` on `ChunkIdx 2` (`|ι| = 4 > 3`), `(1, 1, 1, 1)` is Boolean and sums to `1` yet is
  not one-hot.
* At the exact boundary `|ChunkIdx 1| = 2 = ringChar (ZMod 2)`, Booleanity plus sum-to-1 is exact.
-/
private example :
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let v2 : ChunkIdx 2 → ZMod 2 := fun k => if k = ![true, true] then 0 else 1
    let v3 : ChunkIdx 2 → ZMod 3 := fun _ => 1
    ((∀ k, v2 k * (v2 k - 1) = 0) ∧ ∑ k : ChunkIdx 2, v2 k = 1 ∧ ¬ IsOneHot v2) ∧
      ((∀ k, v3 k * (v3 k - 1) = 0) ∧ ∑ k : ChunkIdx 2, v3 k = 1 ∧ ¬ IsOneHot v3) ∧
      (∀ v : ChunkIdx 1 → ZMod 2, IsOneHot v ↔ (∀ k, v k * (v k - 1) = 0) ∧ ∑ k, v k = 1) := by
  intro _ _ v2 v3
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, ?_⟩
  · rintro ⟨a, _, ha0⟩
    by_cases h : a = ![false, false]
    · subst h
      exact (by decide : v2 ![false, true] ≠ 0) (ha0 ![false, true] (by decide))
    · exact (by decide : v2 ![false, false] ≠ 0) (ha0 ![false, false] (Ne.symm h))
  · rintro ⟨a, _, ha0⟩
    by_cases h : a = ![false, false]
    · subst h
      exact (by decide : v3 ![false, true] ≠ 0) (ha0 ![false, true] (by decide))
    · exact (by decide : v3 ![false, false] ≠ 0) (ha0 ![false, false] (Ne.symm h))
  · intro v
    refine isOneHot_iff_boolean_and_sum_eq_one (Or.inr ?_) v
    rw [ZMod.ringChar_zmod_n]
    simp [ChunkIdx]

end Cslib.Crypto.Protocols.TwistShout
